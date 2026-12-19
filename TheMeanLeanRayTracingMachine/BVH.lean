/-
  TheMeanLeanRayTracingMachine.BVH
  12-Bin 3-Axis Surface Area Heuristic (SAH) Bounding Volume Hierarchy compiler
  producing flat Aila-Laine Dual-AABB arrays, paired with a zero-allocation
  6-register (24-slot × 16-bit) shift-register traversal kernel.
-/
import TheMeanLeanRayTracingMachine.FastArray
import TheMeanLeanRayTracingMachine.Math
import TheMeanLeanRayTracingMachine.Material
import TheMeanLeanRayTracingMachine.Geometry

namespace TheMeanLeanRayTracingMachine

open FastArray

/-! ## Unboxed 24-Slot × 16-Bit CPU Shift-Register Stack (`6 × UInt64`)
    Exposed cleanly so `Proofs.lean` can formally verify LIFO & sentinel invariants! -/

@[always_inline] def stackSentinel : UInt64 := 0xFFFF
@[always_inline] def emptyStackWord : UInt64 := 0xFFFFFFFFFFFFFFFF

structure RegStack24 where
  s0 : UInt64
  s1 : UInt64
  s2 : UInt64
  s3 : UInt64
  s4 : UInt64
  s5 : UInt64
  deriving Repr, BEq, Inhabited

namespace RegStack24

@[always_inline] def empty : RegStack24 :=
  ⟨emptyStackWord, emptyStackWord, emptyStackWord, emptyStackWord, emptyStackWord, emptyStackWord⟩

@[always_inline] def push (st : RegStack24) (nodeId : UInt64) : RegStack24 :=
  let v := nodeId &&& 0xFFFF
  { s5 := (st.s5 <<< 16) ||| (st.s4 >>> 48)
    s4 := (st.s4 <<< 16) ||| (st.s3 >>> 48)
    s3 := (st.s3 <<< 16) ||| (st.s2 >>> 48)
    s2 := (st.s2 <<< 16) ||| (st.s1 >>> 48)
    s1 := (st.s1 <<< 16) ||| (st.s0 >>> 48)
    s0 := (st.s0 <<< 16) ||| v }

@[always_inline] def pop (st : RegStack24) : UInt64 × RegStack24 :=
  let top := st.s0 &&& 0xFFFF
  let st' : RegStack24 :=
    { s0 := (st.s0 >>> 16) ||| (st.s1 <<< 48)
      s1 := (st.s1 >>> 16) ||| (st.s2 <<< 48)
      s2 := (st.s2 >>> 16) ||| (st.s3 <<< 48)
      s3 := (st.s3 >>> 16) ||| (st.s4 <<< 48)
      s4 := (st.s4 >>> 16) ||| (st.s5 <<< 48)
      s5 := (st.s5 >>> 16) ||| ((0xFFFF : UInt64) <<< 48) }
  (top, st')

end RegStack24

/-! ## Leaf Metadata Encoding (`UInt32`) -/

@[always_inline] def leafFlagBit : UInt32 := 0x80000000

@[always_inline] def encodeLeafMeta (first count : Nat) : UInt32 :=
  leafFlagBit ||| ((UInt32.ofNat count &&& 0x7F) <<< 24) ||| (UInt32.ofNat first &&& 0x00FFFFFF)

@[always_inline] def isLeafMeta (metaCode : UInt32) : Bool :=
  (metaCode &&& leafFlagBit) != 0

@[always_inline] def leafFirst (metaCode : UInt32) : USize :=
  (metaCode &&& 0x00FFFFFF).toUSize

@[always_inline] def leafCount (metaCode : UInt32) : UInt32 :=
  (metaCode >>> 24) &&& 0x7F

/-! ## 12-Bin 3-Axis Surface Area Heuristic (SAH) Builder -/

private structure BuildPrim where
  code     : UInt32
  bounds   : AABB
  centroid : Vec3
  deriving Inhabited

private structure BuildState where
  orderedPrims : Array UInt32 := #[]
  bvhBounds    : FloatArray   := FloatArray.empty
  bvhMeta      : Array UInt32 := #[]
  numNodes     : Nat          := 0

private def padAABB (box : AABB) : AABB :=
  let pad := ⟨1.0e-5, 1.0e-5, 1.0e-5⟩
  ⟨box.min - pad, box.max + pad⟩

private def sphereAABB (s : SphereSpec) : AABB :=
  let r := Float.abs s.radius
  let rv := ⟨r, r, r⟩
  let b0 : AABB := ⟨s.center - rv, s.center + rv⟩
  let c1 := s.center + s.velocity
  let b1 : AABB := ⟨c1 - rv, c1 + rv⟩
  padAABB (AABB.union b0 b1)

private def triAABB (t : TriSpec) : AABB :=
  let b := AABB.extendPt (AABB.extendPt ⟨t.v0, t.v0⟩ t.v1) t.v2
  padAABB b

private partial def buildSAHNode (prims : Array BuildPrim) (depth maxLeafPrims : Nat)
    (st : BuildState) : UInt32 × AABB × Nat × Float × BuildState := Id.run do
  let count := prims.size
  let mut totalBox := AABB.empty
  let mut centBox := AABB.empty
  for p in prims do
    totalBox := AABB.union totalBox p.bounds
    centBox := AABB.extendPt centBox p.centroid

  -- Create inline leaf when small enough or at max register-stack depth (23)
  if count <= maxLeafPrims || depth >= 23 || st.numNodes >= 65500 then
    let safeCount := Nat.min count 126
    let first := st.orderedPrims.size
    let mut ord := st.orderedPrims
    for i in [0:safeCount] do
      ord := ord.push prims[i]!.code
    let metaCode := encodeLeafMeta first safeCount
    return (metaCode, totalBox, depth, safeCount.toFloat, { st with orderedPrims := ord })

  -- Evaluate 12-bin SAH across all 3 spatial axes (X=0, Y=1, Z=2)
  let numBins : Nat := 12
  let parentArea := fmax 1.0e-12 (AABB.surfaceArea totalBox)
  let mut bestCost : Float := 1.0e30
  let mut bestAxis : Nat := AABB.maxExtentAxis centBox
  let mut bestSplitBin : Nat := numBins / 2
  let mut foundSpatialSplit : Bool := false

  for axis in [0:3] do
    let cMin := Vec3.comp centBox.min axis
    let cMax := Vec3.comp centBox.max axis
    let extent := cMax - cMin
    if extent > 1.0e-8 then
      let scale := numBins.toFloat / extent
      let mut binBoxes := Array.replicate numBins AABB.empty
      let mut binCounts := Array.replicate numBins (0 : Nat)
      for p in prims do
        let c := Vec3.comp p.centroid axis
        let rawBin := ((c - cMin) * scale).toUInt64.toNat
        let b := if rawBin >= numBins then numBins - 1 else rawBin
        binBoxes := binBoxes.set! b (AABB.union binBoxes[b]! p.bounds)
        binCounts := binCounts.set! b (binCounts[b]! + 1)

      -- Left prefix sweep (numBins - 1 candidate split planes)
      let numSplits := numBins - 1
      let mut leftAreas := Array.replicate numSplits 0.0
      let mut leftCounts := Array.replicate numSplits (0 : Nat)
      let mut accBoxL := AABB.empty
      let mut accCntL : Nat := 0
      for i in [0:numSplits] do
        accBoxL := AABB.union accBoxL binBoxes[i]!
        accCntL := accCntL + binCounts[i]!
        leftAreas := leftAreas.set! i (AABB.surfaceArea accBoxL)
        leftCounts := leftCounts.set! i accCntL

      -- Right suffix sweep & SAH evaluation
      let mut accBoxR := AABB.empty
      let mut accCntR : Nat := 0
      for rev in [0:numSplits] do
        let splitIdx := numSplits - 1 - rev
        accBoxR := AABB.union accBoxR binBoxes[splitIdx + 1]!
        accCntR := accCntR + binCounts[splitIdx + 1]!
        let lc := leftCounts[splitIdx]!
        let rc := accCntR
        if lc > 0 && rc > 0 then
          let la := leftAreas[splitIdx]!
          let ra := AABB.surfaceArea accBoxR
          let sahCost := 1.0 + (la * lc.toFloat + ra * rc.toFloat) / parentArea
          if sahCost < bestCost then
            bestCost := sahCost
            bestAxis := axis
            bestSplitBin := splitIdx + 1
            foundSpatialSplit := true

  -- If SAH says leaf is cheaper AND count fits inside inline unrolled leaf (<= 4), stop here!
  if foundSpatialSplit && bestCost >= count.toFloat && count <= 4 then
    let first := st.orderedPrims.size
    let mut ord := st.orderedPrims
    for p in prims do
      ord := ord.push p.code
    let metaCode := encodeLeafMeta first count
    return (metaCode, totalBox, depth, count.toFloat, { st with orderedPrims := ord })

  -- Partition primitives into leftPrims and rightPrims
  let mut leftPrims : Array BuildPrim := Array.mkEmpty (count / 2 + 4)
  let mut rightPrims : Array BuildPrim := Array.mkEmpty (count / 2 + 4)

  if foundSpatialSplit then
    let cMin := Vec3.comp centBox.min bestAxis
    let cMax := Vec3.comp centBox.max bestAxis
    let scale := numBins.toFloat / (cMax - cMin)
    for p in prims do
      let c := Vec3.comp p.centroid bestAxis
      let rawBin := ((c - cMin) * scale).toUInt64.toNat
      let b := if rawBin >= numBins then numBins - 1 else rawBin
      if b < bestSplitBin then
        leftPrims := leftPrims.push p
      else
        rightPrims := rightPrims.push p

  -- Guaranteed object-median fallback whenever centroids overlap (ensures count halves every level!)
  if leftPrims.isEmpty || rightPrims.isEmpty then
    let sorted := prims.qsort (fun a b => Vec3.comp a.centroid bestAxis < Vec3.comp b.centroid bestAxis)
    let mid := count / 2
    leftPrims := sorted.extract 0 mid
    rightPrims := sorted.extract mid count

  -- Reserve interior node index in DFS pre-order for L1/L2 cache locality!
  let nodeIdx := st.numNodes
  let mut boundsArr := st.bvhBounds
  for _ in [0:12] do
    boundsArr := boundsArr.push 0.0
  let mut metaArr := st.bvhMeta
  metaArr := metaArr.push 0
  metaArr := metaArr.push 0
  let stReserved : BuildState :=
    { st with bvhBounds := boundsArr, bvhMeta := metaArr, numNodes := nodeIdx + 1 }

  let (leftMeta, leftBox, leftD, leftSah, stAfterL) :=
    buildSAHNode leftPrims (depth + 1) maxLeafPrims stReserved
  let (rightMeta, rightBox, rightD, rightSah, stAfterR) :=
    buildSAHNode rightPrims (depth + 1) maxLeafPrims stAfterL

  -- Write Dual-AABB bounds (12 Floats) and children metadata (2 UInt32s) into reserved slot
  let bBase := USize.ofNat (nodeIdx * 12)
  let mut fb := stAfterR.bvhBounds
  fb := fset fb (bBase + 0)  leftBox.min.x
  fb := fset fb (bBase + 1)  leftBox.min.y
  fb := fset fb (bBase + 2)  leftBox.min.z
  fb := fset fb (bBase + 3)  leftBox.max.x
  fb := fset fb (bBase + 4)  leftBox.max.y
  fb := fset fb (bBase + 5)  leftBox.max.z
  fb := fset fb (bBase + 6)  rightBox.min.x
  fb := fset fb (bBase + 7)  rightBox.min.y
  fb := fset fb (bBase + 8)  rightBox.min.z
  fb := fset fb (bBase + 9)  rightBox.max.x
  fb := fset fb (bBase + 10) rightBox.max.y
  fb := fset fb (bBase + 11) rightBox.max.z

  let mBase := USize.ofNat (nodeIdx * 2)
  let mut fm := stAfterR.bvhMeta
  fm := u32set fm (mBase + 0) leftMeta
  fm := u32set fm (mBase + 1) rightMeta

  let nodeSah := 1.0 + (AABB.surfaceArea leftBox * leftSah + AABB.surfaceArea rightBox * rightSah) / parentArea
  let maxD := Nat.max leftD rightD
  return (UInt32.ofNat nodeIdx, totalBox, maxD, nodeSah, { stAfterR with bvhBounds := fb, bvhMeta := fm })

/-- Compile a `SceneBuilder` into flat SoA arrays and an Aila-Laine SAH BVH. -/
def compileScene (builder : SceneBuilder) : SceneData := Id.run do
  -- Ensure at least 1 default material exists
  let mats := if builder.materials.isEmpty then #[MaterialDesc.diffuse ⟨0.7, 0.7, 0.7⟩] else builder.materials
  let mut matParams := FloatArray.emptyWithCapacity (mats.size * 12)
  let mut matCodes : Array UInt32 := Array.mkEmpty mats.size
  for m in mats do
    matParams := matParams.push m.color1.x
    matParams := matParams.push m.color1.y
    matParams := matParams.push m.color1.z
    matParams := matParams.push m.color2.x
    matParams := matParams.push m.color2.y
    matParams := matParams.push m.color2.z
    matParams := matParams.push m.roughness
    matParams := matParams.push m.ior
    matParams := matParams.push m.texScale
    matParams := matParams.push m.emission.x
    matParams := matParams.push m.emission.y
    matParams := matParams.push m.emission.z
    let code : UInt32 := (m.tex.toCode <<< 8) ||| m.kind.toCode
    matCodes := matCodes.push code

  let isEmissiveMat := fun (mid : UInt32) =>
    let idx := mid.toNat
    if h : idx < mats.size then
      let m := mats[idx]
      m.kind == .emissive || Vec3.maxComp m.emission > 0.05
    else false

  -- Flatten spheres + motion velocities + collect emissive lights + build primitives
  let numS := builder.spheres.size
  let numT := builder.triangles.size
  let totalPrims := numS + numT
  let hasMotion := builder.spheres.any (fun s => Vec3.lenSq s.velocity > 1.0e-12)
  let mut sphereGeom := FloatArray.emptyWithCapacity (numS * 4)
  let mut sphereVel := FloatArray.emptyWithCapacity (if hasMotion then numS * 3 else 0)
  let mut sphereMat : Array UInt32 := Array.mkEmpty numS
  let mut lightCodes : Array UInt32 := #[]
  let mut buildPrims : Array BuildPrim := Array.mkEmpty totalPrims

  for i in [0:numS] do
    let s := builder.spheres[i]!
    sphereGeom := sphereGeom.push s.center.x
    sphereGeom := sphereGeom.push s.center.y
    sphereGeom := sphereGeom.push s.center.z
    sphereGeom := sphereGeom.push s.radius
    if hasMotion then
      sphereVel := sphereVel.push s.velocity.x
      sphereVel := sphereVel.push s.velocity.y
      sphereVel := sphereVel.push s.velocity.z
    sphereMat := sphereMat.push s.matId
    let pCode := encodeSpherePrim (UInt32.ofNat i)
    if isEmissiveMat s.matId then
      lightCodes := lightCodes.push pCode
    let box := sphereAABB s
    buildPrims := buildPrims.push ⟨pCode, box, AABB.centroid box⟩

  -- Flatten triangles (precomputing e1 = v1 - v0, e2 = v2 - v0 for Möller–Trumbore)
  let mut triGeom := FloatArray.emptyWithCapacity (numT * 9)
  let mut triNorm := FloatArray.emptyWithCapacity (numT * 9)
  let mut triMat : Array UInt32 := Array.mkEmpty numT

  for i in [0:numT] do
    let t := builder.triangles[i]!
    let e1 := t.v1 - t.v0
    let e2 := t.v2 - t.v0
    triGeom := triGeom.push t.v0.x
    triGeom := triGeom.push t.v0.y
    triGeom := triGeom.push t.v0.z
    triGeom := triGeom.push e1.x
    triGeom := triGeom.push e1.y
    triGeom := triGeom.push e1.z
    triGeom := triGeom.push e2.x
    triGeom := triGeom.push e2.y
    triGeom := triGeom.push e2.z
    triNorm := triNorm.push t.n0.x
    triNorm := triNorm.push t.n0.y
    triNorm := triNorm.push t.n0.z
    triNorm := triNorm.push t.n1.x
    triNorm := triNorm.push t.n1.y
    triNorm := triNorm.push t.n1.z
    triNorm := triNorm.push t.n2.x
    triNorm := triNorm.push t.n2.y
    triNorm := triNorm.push t.n2.z
    triMat := triMat.push t.matId
    let pCode := encodeTriPrim (UInt32.ofNat i)
    if isEmissiveMat t.matId then
      lightCodes := lightCodes.push pCode
    let box := triAABB t
    buildPrims := buildPrims.push ⟨pCode, box, AABB.centroid box⟩

  if buildPrims.isEmpty then
    return {
      matParams := matParams, matCodes := matCodes
      sphereGeom := sphereGeom, sphereVel := sphereVel, sphereMat := sphereMat
      numSpheres := 0, hasMotionBlur := false
      triGeom := triGeom, triNorm := triNorm, triMat := triMat, numTriangles := 0
      lightPrimCodes := lightCodes
      bvhPrims := #[], bvhBounds := FloatArray.empty, bvhMeta := #[]
      rootMeta := encodeLeafMeta 0 0, rootBounds := AABB.empty
      numBvhNodes := 0, bvhMaxDepth := 0, bvhSahCost := 0.0
      sky := builder.sky, envMap := builder.envMap, cameraCfg := builder.camera
    }

  -- Adapt maxLeafPrims only for ultra-massive (>150k prim) scenes so interior nodes < 65,535
  let maxLeafPrims := if totalPrims > 140000 then 8 else 4
  let initSt : BuildState := {
    orderedPrims := Array.mkEmpty totalPrims
    bvhBounds := FloatArray.emptyWithCapacity (totalPrims * 12)
    bvhMeta := Array.mkEmpty (totalPrims * 2)
    numNodes := 0
  }
  let (rootMeta, rootBox, maxD, sahCost, finalSt) :=
    buildSAHNode buildPrims 0 maxLeafPrims initSt

  return {
    matParams := matParams, matCodes := matCodes
    sphereGeom := sphereGeom, sphereVel := sphereVel, sphereMat := sphereMat
    numSpheres := numS, hasMotionBlur := hasMotion
    triGeom := triGeom, triNorm := triNorm, triMat := triMat, numTriangles := numT
    lightPrimCodes := lightCodes
    bvhPrims := finalSt.orderedPrims
    bvhBounds := finalSt.bvhBounds
    bvhMeta := finalSt.bvhMeta
    rootMeta := rootMeta
    rootBounds := rootBox
    numBvhNodes := finalSt.numNodes
    bvhMaxDepth := maxD
    bvhSahCost := sahCost
    sky := builder.sky
    envMap := builder.envMap
    cameraCfg := builder.camera
  }

/-! ## Zero-Allocation BVH Traversal Kernels (`bvhClosestHit` & `bvhAnyHit`) -/

/-- Hardware FMA-fused branchless slab intersection test:
    Uses precomputed `negOxInvDx = -(ox * invDx)` so `minX * invDx + negOxInvDx` compiles
    to a single 1-cycle ARM64/x86 Fused Multiply-Add (`FMADD`) instruction! -/
@[always_inline] def aabbHitFMA
    (minX minY minZ maxX maxY maxZ : Float)
    (invDx invDy invDz negOxInvDx negOyInvDy negOzInvDz maxT : Float) : Float :=
  let tx0 := minX * invDx + negOxInvDx
  let tx1 := maxX * invDx + negOxInvDx
  let tminX := fmin tx0 tx1
  let tmaxX := fmax tx0 tx1
  let ty0 := minY * invDy + negOyInvDy
  let ty1 := maxY * invDy + negOyInvDy
  let tminY := fmin ty0 ty1
  let tmaxY := fmax ty0 ty1
  let tz0 := minZ * invDz + negOzInvDz
  let tz1 := maxZ * invDz + negOzInvDz
  let tminZ := fmin tz0 tz1
  let tmaxZ := fmax tz0 tz1
  let tEnter := fmax rayEps (fmax tminX (fmax tminY tminZ))
  let tExit  := fmin maxT (fmin tmaxX (fmin tmaxY tmaxZ))
  if tEnter <= tExit then tEnter else rayInf

/-- Backwards-compatible wrapper around `aabbHitFMA`. -/
@[always_inline] def aabbHitT
    (minX minY minZ maxX maxY maxZ : Float)
    (ox oy oz invDx invDy invDz maxT : Float) : Float :=
  aabbHitFMA minX minY minZ maxX maxY maxZ
    invDx invDy invDz (-(ox * invDx)) (-(oy * invDy)) (-(oz * invDz)) maxT

/-- Unboxed tail-recursive closest-hit BVH traversal returning ONLY `hitPrim : UInt32`
    in a single CPU register (`0xFFFFFFFF` = miss).
    Carries `(leafPtr, leafRem, pendingLeaf)` in registers so `intersectPrimT` is emitted
    once (fitting completely in L1 I-cache) with zero heap allocations for any leaf size! -/
partial def bvhClosestLoop
    (bvhBounds : @& FloatArray) (bvhMeta bvhPrims : @& Array UInt32)
    (sphereGeom sphereVel triGeom : @& FloatArray) (hasMotion : Bool)
    (ox oy oz dx dy dz invDx invDy invDz rayTime : Float)
    (cur : UInt64) (s0 s1 s2 s3 s4 s5 : UInt64)
    (leafPtr : USize) (leafRem pendingLeaf : UInt32)
    (hitT : Float) (hitPrim : UInt32) : UInt32 :=
  if leafRem != 0 then
    let pCode := u32get bvhPrims leafPtr
    let t := intersectPrimMotionT sphereGeom sphereVel triGeom hasMotion pCode ox oy oz dx dy dz rayTime rayEps hitT
    let hitT' := if t < hitT then t else hitT
    let hitPrim' := if t < hitT then pCode else hitPrim
    bvhClosestLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
      ox oy oz dx dy dz invDx invDy invDz rayTime cur s0 s1 s2 s3 s4 s5
      (leafPtr + 1) (leafRem - 1) pendingLeaf hitT' hitPrim'
  else if pendingLeaf != 0 then
    bvhClosestLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
      ox oy oz dx dy dz invDx invDy invDz rayTime cur s0 s1 s2 s3 s4 s5
      (leafFirst pendingLeaf) (leafCount pendingLeaf) 0 hitT hitPrim
  else if cur == 0xFFFF then
    hitPrim
  else
    let nodeIdx := cur.toUSize
    let bBase := nodeIdx * 12
    let mBase := nodeIdx * 2
    let bSz := bvhBounds.usize
    if hb : (12 : USize) ≤ bSz ∧ bBase ≤ bSz - (12 : USize) then
      let lMinX := bvhBounds.uget (bBase + 0)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let lMinY := bvhBounds.uget (bBase + 1)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let lMinZ := bvhBounds.uget (bBase + 2)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let lMaxX := bvhBounds.uget (bBase + 3)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let lMaxY := bvhBounds.uget (bBase + 4)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let lMaxZ := bvhBounds.uget (bBase + 5)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMinX := bvhBounds.uget (bBase + 6)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMinY := bvhBounds.uget (bBase + 7)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMinZ := bvhBounds.uget (bBase + 8)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMaxX := bvhBounds.uget (bBase + 9)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMaxY := bvhBounds.uget (bBase + 10) (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMaxZ := bvhBounds.uget (bBase + 11) (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))

      let leftMeta  := u32get bvhMeta (mBase + 0)
      let rightMeta := u32get bvhMeta (mBase + 1)

      let negOx := -(ox * invDx)
      let negOy := -(oy * invDy)
      let negOz := -(oz * invDz)
      let tL := aabbHitFMA lMinX lMinY lMinZ lMaxX lMaxY lMaxZ invDx invDy invDz negOx negOy negOz hitT
      let tR := aabbHitFMA rMinX rMinY rMinZ rMaxX rMaxY rMaxZ invDx invDy invDz negOx negOy negOz hitT

      let swap := tR < tL
      let nearT    := if swap then tR else tL
      let farT     := if swap then tL else tR
      let nearMeta := if swap then rightMeta else leftMeta
      let farMeta  := if swap then leftMeta else rightMeta

      if nearT >= hitT then
        let (next, st') := RegStack24.pop ⟨s0, s1, s2, s3, s4, s5⟩
        bvhClosestLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
          ox oy oz dx dy dz invDx invDy invDz rayTime next st'.s0 st'.s1 st'.s2 st'.s3 st'.s4 st'.s5
          0 0 0 hitT hitPrim
      else if isLeafMeta nearMeta then
        let nPtr := leafFirst nearMeta
        let nRem := leafCount nearMeta
        if farT < hitT then
          if isLeafMeta farMeta then
            let (next, st') := RegStack24.pop ⟨s0, s1, s2, s3, s4, s5⟩
            bvhClosestLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
              ox oy oz dx dy dz invDx invDy invDz rayTime next st'.s0 st'.s1 st'.s2 st'.s3 st'.s4 st'.s5
              nPtr nRem farMeta hitT hitPrim
          else
            bvhClosestLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
              ox oy oz dx dy dz invDx invDy invDz rayTime farMeta.toUInt64 s0 s1 s2 s3 s4 s5
              nPtr nRem 0 hitT hitPrim
        else
          let (next, st') := RegStack24.pop ⟨s0, s1, s2, s3, s4, s5⟩
          bvhClosestLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
            ox oy oz dx dy dz invDx invDy invDz rayTime next st'.s0 st'.s1 st'.s2 st'.s3 st'.s4 st'.s5
            nPtr nRem 0 hitT hitPrim
      else
        if farT < hitT then
          if isLeafMeta farMeta then
            bvhClosestLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
              ox oy oz dx dy dz invDx invDy invDz rayTime nearMeta.toUInt64 s0 s1 s2 s3 s4 s5
              (leafFirst farMeta) (leafCount farMeta) 0 hitT hitPrim
          else
            let st' := RegStack24.push ⟨s0, s1, s2, s3, s4, s5⟩ farMeta.toUInt64
            bvhClosestLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
              ox oy oz dx dy dz invDx invDy invDz rayTime nearMeta.toUInt64 st'.s0 st'.s1 st'.s2 st'.s3 st'.s4 st'.s5
              0 0 0 hitT hitPrim
        else
          bvhClosestLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
            ox oy oz dx dy dz invDx invDy invDz rayTime nearMeta.toUInt64 s0 s1 s2 s3 s4 s5
            0 0 0 hitT hitPrim
    else
      hitPrim

/-- Early-exit shadow-ray occlusion test (`true` = occluded within `(rayEps, maxT)`).
    Zero heap allocations and single-instance L1-I-cache-resident primitive test! -/
partial def bvhAnyLoop
    (bvhBounds : @& FloatArray) (bvhMeta bvhPrims : @& Array UInt32)
    (sphereGeom sphereVel triGeom : @& FloatArray) (hasMotion : Bool)
    (ox oy oz dx dy dz invDx invDy invDz maxT rayTime : Float)
    (cur : UInt64) (s0 s1 s2 s3 s4 s5 : UInt64)
    (leafPtr : USize) (leafRem pendingLeaf : UInt32) : Bool :=
  if leafRem != 0 then
    let pCode := u32get bvhPrims leafPtr
    let t := intersectPrimMotionT sphereGeom sphereVel triGeom hasMotion pCode ox oy oz dx dy dz rayTime rayEps maxT
    if t < maxT then
      true
    else
      bvhAnyLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
        ox oy oz dx dy dz invDx invDy invDz maxT rayTime cur s0 s1 s2 s3 s4 s5
        (leafPtr + 1) (leafRem - 1) pendingLeaf
  else if pendingLeaf != 0 then
    bvhAnyLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
      ox oy oz dx dy dz invDx invDy invDz maxT rayTime cur s0 s1 s2 s3 s4 s5
      (leafFirst pendingLeaf) (leafCount pendingLeaf) 0
  else if cur == 0xFFFF then
    false
  else
    let nodeIdx := cur.toUSize
    let bBase := nodeIdx * 12
    let mBase := nodeIdx * 2
    let bSz := bvhBounds.usize
    if hb : (12 : USize) ≤ bSz ∧ bBase ≤ bSz - (12 : USize) then
      let lMinX := bvhBounds.uget (bBase + 0)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let lMinY := bvhBounds.uget (bBase + 1)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let lMinZ := bvhBounds.uget (bBase + 2)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let lMaxX := bvhBounds.uget (bBase + 3)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let lMaxY := bvhBounds.uget (bBase + 4)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let lMaxZ := bvhBounds.uget (bBase + 5)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMinX := bvhBounds.uget (bBase + 6)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMinY := bvhBounds.uget (bBase + 7)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMinZ := bvhBounds.uget (bBase + 8)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMaxX := bvhBounds.uget (bBase + 9)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMaxY := bvhBounds.uget (bBase + 10) (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMaxZ := bvhBounds.uget (bBase + 11) (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))

      let leftMeta  := u32get bvhMeta (mBase + 0)
      let rightMeta := u32get bvhMeta (mBase + 1)

      let negOx := -(ox * invDx)
      let negOy := -(oy * invDy)
      let negOz := -(oz * invDz)
      let tL := aabbHitFMA lMinX lMinY lMinZ lMaxX lMaxY lMaxZ invDx invDy invDz negOx negOy negOz maxT
      let tR := aabbHitFMA rMinX rMinY rMinZ rMaxX rMaxY rMaxZ invDx invDy invDz negOx negOy negOz maxT

      let swap := tR < tL
      let nearT    := if swap then tR else tL
      let farT     := if swap then tL else tR
      let nearMeta := if swap then rightMeta else leftMeta
      let farMeta  := if swap then leftMeta else rightMeta

      if nearT >= maxT then
        let (next, st') := RegStack24.pop ⟨s0, s1, s2, s3, s4, s5⟩
        bvhAnyLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
          ox oy oz dx dy dz invDx invDy invDz maxT rayTime next st'.s0 st'.s1 st'.s2 st'.s3 st'.s4 st'.s5
          0 0 0
      else if isLeafMeta nearMeta then
        let nPtr := leafFirst nearMeta
        let nRem := leafCount nearMeta
        if farT < maxT then
          if isLeafMeta farMeta then
            let (next, st') := RegStack24.pop ⟨s0, s1, s2, s3, s4, s5⟩
            bvhAnyLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
              ox oy oz dx dy dz invDx invDy invDz maxT rayTime next st'.s0 st'.s1 st'.s2 st'.s3 st'.s4 st'.s5
              nPtr nRem farMeta
          else
            bvhAnyLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
              ox oy oz dx dy dz invDx invDy invDz maxT rayTime farMeta.toUInt64 s0 s1 s2 s3 s4 s5
              nPtr nRem 0
        else
          let (next, st') := RegStack24.pop ⟨s0, s1, s2, s3, s4, s5⟩
          bvhAnyLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
            ox oy oz dx dy dz invDx invDy invDz maxT rayTime next st'.s0 st'.s1 st'.s2 st'.s3 st'.s4 st'.s5
            nPtr nRem 0
      else
        if farT < maxT then
          if isLeafMeta farMeta then
            bvhAnyLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
              ox oy oz dx dy dz invDx invDy invDz maxT rayTime nearMeta.toUInt64 s0 s1 s2 s3 s4 s5
              (leafFirst farMeta) (leafCount farMeta) 0
          else
            let st' := RegStack24.push ⟨s0, s1, s2, s3, s4, s5⟩ farMeta.toUInt64
            bvhAnyLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
              ox oy oz dx dy dz invDx invDy invDz maxT rayTime nearMeta.toUInt64 st'.s0 st'.s1 st'.s2 st'.s3 st'.s4 st'.s5
              0 0 0
        else
          bvhAnyLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
            ox oy oz dx dy dz invDx invDy invDz maxT rayTime nearMeta.toUInt64 s0 s1 s2 s3 s4 s5
            0 0 0
    else
      false

/-- Top-level closest-hit query against `scene` returning `primCode` (`0xFFFFFFFF` = miss). -/
@[inline] def bvhClosestHit (scene : @& SceneData) (ro rd : Vec3)
    (maxT : Float := rayInf) (rayTime : Float := 0.0) : UInt32 :=
  let invDx := safeInv rd.x
  let invDy := safeInv rd.y
  let invDz := safeInv rd.z
  let w := emptyStackWord
  if isLeafMeta scene.rootMeta then
    bvhClosestLoop scene.bvhBounds scene.bvhMeta scene.bvhPrims
      scene.sphereGeom scene.sphereVel scene.triGeom scene.hasMotionBlur
      ro.x ro.y ro.z rd.x rd.y rd.z invDx invDy invDz rayTime
      0xFFFF w w w w w w (leafFirst scene.rootMeta) (leafCount scene.rootMeta) 0 maxT missPrim
  else
    bvhClosestLoop scene.bvhBounds scene.bvhMeta scene.bvhPrims
      scene.sphereGeom scene.sphereVel scene.triGeom scene.hasMotionBlur
      ro.x ro.y ro.z rd.x rd.y rd.z invDx invDy invDz rayTime
      scene.rootMeta.toUInt64 w w w w w w 0 0 0 maxT missPrim

@[inline] def bvhAnyHit (scene : @& SceneData) (ro rd : Vec3)
    (maxT : Float) (rayTime : Float := 0.0) : Bool :=
  let invDx := safeInv rd.x
  let invDy := safeInv rd.y
  let invDz := safeInv rd.z
  let w := emptyStackWord
  if isLeafMeta scene.rootMeta then
    bvhAnyLoop scene.bvhBounds scene.bvhMeta scene.bvhPrims
      scene.sphereGeom scene.sphereVel scene.triGeom scene.hasMotionBlur
      ro.x ro.y ro.z rd.x rd.y rd.z invDx invDy invDz maxT rayTime
      0xFFFF w w w w w w (leafFirst scene.rootMeta) (leafCount scene.rootMeta) 0
  else
    bvhAnyLoop scene.bvhBounds scene.bvhMeta scene.bvhPrims
      scene.sphereGeom scene.sphereVel scene.triGeom scene.hasMotionBlur
      ro.x ro.y ro.z rd.x rd.y rd.z invDx invDy invDz maxT rayTime
      scene.rootMeta.toUInt64 w w w w w w 0 0 0

/-- Early-exit shadow-ray occlusion query returning the occluding `primCode` (`missPrim` = unoccluded!)
    so callers can cache the last shadow occluder across coherent rays and skip BVH traversal entirely! -/
partial def bvhAnyOccluderLoop
    (bvhBounds : @& FloatArray) (bvhMeta bvhPrims : @& Array UInt32)
    (sphereGeom sphereVel triGeom : @& FloatArray) (hasMotion : Bool)
    (ox oy oz dx dy dz invDx invDy invDz maxT rayTime : Float)
    (cur : UInt64) (s0 s1 s2 s3 s4 s5 : UInt64)
    (leafPtr : USize) (leafRem pendingLeaf : UInt32) : UInt32 :=
  if leafRem != 0 then
    let pCode := u32get bvhPrims leafPtr
    let t := intersectPrimMotionT sphereGeom sphereVel triGeom hasMotion pCode ox oy oz dx dy dz rayTime rayEps maxT
    if t < maxT then
      pCode
    else
      bvhAnyOccluderLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
        ox oy oz dx dy dz invDx invDy invDz maxT rayTime cur s0 s1 s2 s3 s4 s5
        (leafPtr + 1) (leafRem - 1) pendingLeaf
  else if pendingLeaf != 0 then
    bvhAnyOccluderLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
      ox oy oz dx dy dz invDx invDy invDz maxT rayTime cur s0 s1 s2 s3 s4 s5
      (leafFirst pendingLeaf) (leafCount pendingLeaf) 0
  else if cur == 0xFFFF then
    missPrim
  else
    let nodeIdx := cur.toUSize
    let bBase := nodeIdx * 12
    let mBase := nodeIdx * 2
    let bSz := bvhBounds.usize
    if hb : (12 : USize) ≤ bSz ∧ bBase ≤ bSz - (12 : USize) then
      let lMinX := bvhBounds.uget (bBase + 0)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let lMinY := bvhBounds.uget (bBase + 1)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let lMinZ := bvhBounds.uget (bBase + 2)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let lMaxX := bvhBounds.uget (bBase + 3)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let lMaxY := bvhBounds.uget (bBase + 4)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let lMaxZ := bvhBounds.uget (bBase + 5)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMinX := bvhBounds.uget (bBase + 6)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMinY := bvhBounds.uget (bBase + 7)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMinZ := bvhBounds.uget (bBase + 8)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMaxX := bvhBounds.uget (bBase + 9)  (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMaxY := bvhBounds.uget (bBase + 10) (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))
      let rMaxZ := bvhBounds.uget (bBase + 11) (usize_offset_in_bounds rfl hb.1 hb.2 (usize_lit_lt (by decide) (by decide)))

      let leftMeta  := u32get bvhMeta (mBase + 0)
      let rightMeta := u32get bvhMeta (mBase + 1)

      let negOx := -(ox * invDx)
      let negOy := -(oy * invDy)
      let negOz := -(oz * invDz)
      let tL := aabbHitFMA lMinX lMinY lMinZ lMaxX lMaxY lMaxZ invDx invDy invDz negOx negOy negOz maxT
      let tR := aabbHitFMA rMinX rMinY rMinZ rMaxX rMaxY rMaxZ invDx invDy invDz negOx negOy negOz maxT

      let swap := tR < tL
      let nearT    := if swap then tR else tL
      let farT     := if swap then tL else tR
      let nearMeta := if swap then rightMeta else leftMeta
      let farMeta  := if swap then leftMeta else rightMeta

      if nearT >= maxT then
        let (next, st') := RegStack24.pop ⟨s0, s1, s2, s3, s4, s5⟩
        bvhAnyOccluderLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
          ox oy oz dx dy dz invDx invDy invDz maxT rayTime next st'.s0 st'.s1 st'.s2 st'.s3 st'.s4 st'.s5
          0 0 0
      else if isLeafMeta nearMeta then
        let nPtr := leafFirst nearMeta
        let nRem := leafCount nearMeta
        if farT < maxT then
          if isLeafMeta farMeta then
            let (next, st') := RegStack24.pop ⟨s0, s1, s2, s3, s4, s5⟩
            bvhAnyOccluderLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
              ox oy oz dx dy dz invDx invDy invDz maxT rayTime next st'.s0 st'.s1 st'.s2 st'.s3 st'.s4 st'.s5
              nPtr nRem farMeta
          else
            bvhAnyOccluderLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
              ox oy oz dx dy dz invDx invDy invDz maxT rayTime farMeta.toUInt64 s0 s1 s2 s3 s4 s5
              nPtr nRem 0
        else
          let (next, st') := RegStack24.pop ⟨s0, s1, s2, s3, s4, s5⟩
          bvhAnyOccluderLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
            ox oy oz dx dy dz invDx invDy invDz maxT rayTime next st'.s0 st'.s1 st'.s2 st'.s3 st'.s4 st'.s5
            nPtr nRem 0
      else
        if farT < maxT then
          if isLeafMeta farMeta then
            bvhAnyOccluderLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
              ox oy oz dx dy dz invDx invDy invDz maxT rayTime nearMeta.toUInt64 s0 s1 s2 s3 s4 s5
              (leafFirst farMeta) (leafCount farMeta) 0
          else
            let st' := RegStack24.push ⟨s0, s1, s2, s3, s4, s5⟩ farMeta.toUInt64
            bvhAnyOccluderLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
              ox oy oz dx dy dz invDx invDy invDz maxT rayTime nearMeta.toUInt64 st'.s0 st'.s1 st'.s2 st'.s3 st'.s4 st'.s5
              0 0 0
        else
          bvhAnyOccluderLoop bvhBounds bvhMeta bvhPrims sphereGeom sphereVel triGeom hasMotion
            ox oy oz dx dy dz invDx invDy invDz maxT rayTime nearMeta.toUInt64 s0 s1 s2 s3 s4 s5
            0 0 0
    else
      missPrim

/-- Shadow-ray query with Last-Hit Occluder Cache (`cachedPrim`):
    Tests `cachedPrim` first in `O(1)` (~3 ns) before touching the BVH, returning the occluding
    `primCode` (`missPrim` if unoccluded) in a single unboxed `UInt32` register! -/
@[inline] def bvhAnyHitCached (scene : @& SceneData) (ro rd : Vec3)
    (maxT : Float) (rayTime : Float := 0.0) (cachedPrim : UInt32 := missPrim) : UInt32 :=
  if cachedPrim != missPrim &&
     intersectPrimMotionT scene.sphereGeom scene.sphereVel scene.triGeom scene.hasMotionBlur
       cachedPrim ro.x ro.y ro.z rd.x rd.y rd.z rayTime rayEps maxT < maxT then
    cachedPrim
  else
    let invDx := safeInv rd.x
    let invDy := safeInv rd.y
    let invDz := safeInv rd.z
    let w := emptyStackWord
    if isLeafMeta scene.rootMeta then
      bvhAnyOccluderLoop scene.bvhBounds scene.bvhMeta scene.bvhPrims
        scene.sphereGeom scene.sphereVel scene.triGeom scene.hasMotionBlur
        ro.x ro.y ro.z rd.x rd.y rd.z invDx invDy invDz maxT rayTime
        0xFFFF w w w w w w (leafFirst scene.rootMeta) (leafCount scene.rootMeta) 0
    else
      bvhAnyOccluderLoop scene.bvhBounds scene.bvhMeta scene.bvhPrims
        scene.sphereGeom scene.sphereVel scene.triGeom scene.hasMotionBlur
        ro.x ro.y ro.z rd.x rd.y rd.z invDx invDy invDz maxT rayTime
        scene.rootMeta.toUInt64 w w w w w w 0 0 0

end TheMeanLeanRayTracingMachine
