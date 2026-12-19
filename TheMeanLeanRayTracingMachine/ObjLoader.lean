/-
  TheMeanLeanRayTracingMachine.ObjLoader
  100% Pure-Lean Wavefront `.obj` + `.mtl` 3D Mesh Parser, Exporter, Automatic
  Area-Weighted Smooth Vertex Normal Reconstructor, and Studio Showcase Staging.
-/
import TheMeanLeanRayTracingMachine.FastArray
import TheMeanLeanRayTracingMachine.Math
import TheMeanLeanRayTracingMachine.Material
import TheMeanLeanRayTracingMachine.EnvMap
import TheMeanLeanRayTracingMachine.Geometry

namespace TheMeanLeanRayTracingMachine

/-! ## Pure-Lean Floating-Point & Integer Token Parsers for `.obj` / `.mtl` -/

private def parseDecimalFloat (tok : String) : Option Float := Id.run do
  let s := tok.trimAscii.toString
  if s.isEmpty then return none
  let chars := s.toList
  let (neg, rest0) :=
    match chars with
    | '-' :: tl => (true, tl)
    | '+' :: tl => (false, tl)
    | _         => (false, chars)
  let mut intPart : Float := 0.0
  let mut fracPart : Float := 0.0
  let mut fracDiv : Float := 1.0
  let mut inFrac := false
  let mut seenDigit := false
  let mut tail := rest0
  while !tail.isEmpty do
    let c := tail.head!
    if c >= '0' && c <= '9' then
      seenDigit := true
      let d := (c.toNat - '0'.toNat).toFloat
      if !inFrac then
        intPart := intPart * 10.0 + d
      else
        fracDiv := fracDiv * 10.0
        fracPart := fracPart + d / fracDiv
      tail := tail.tail!
    else if c == '.' && !inFrac then
      inFrac := true
      tail := tail.tail!
    else if c == 'e' || c == 'E' then
      break
    else
      return none
  if !seenDigit then return none
  let mut baseVal := intPart + fracPart
  if !tail.isEmpty then
    let c := tail.head!
    if c == 'e' || c == 'E' then
      let expChars := tail.tail!
      let (expNeg, expDigits) :=
        match expChars with
        | '-' :: tl => (true, tl)
        | '+' :: tl => (false, tl)
        | _         => (false, expChars)
      if expDigits.isEmpty then return none
      let mut expVal : Nat := 0
      for ec in expDigits do
        if ec >= '0' && ec <= '9' then
          expVal := expVal * 10 + (ec.toNat - '0'.toNat)
        else
          return none
      let p10 := Float.pow 10.0 expVal.toFloat
      baseVal := if expNeg then baseVal / p10 else baseVal * p10
  return some (if neg then -baseVal else baseVal)

private def parseSignedInt (tok : String) : Option Int :=
  let s := tok.trimAscii.toString
  if s.isEmpty then none
  else if s.startsWith "-" then
    ((s.drop 1).toNat?).map (fun n => -(Int.ofNat n))
  else if s.startsWith "+" then
    ((s.drop 1).toNat?).map Int.ofNat
  else
    s.toNat?.map Int.ofNat

/-- Resolve 1-based positive or relative negative Wavefront OBJ index into 0-based `[0, total)`. -/
@[always_inline] private def resolveObjIndex (rawIdx : Int) (total : Nat) : Option Nat :=
  if rawIdx > 0 then
    let i := rawIdx.toNat - 1
    if i < total then some i else none
  else if rawIdx < 0 then
    let offset := (-rawIdx).toNat
    if offset <= total then some (total - offset) else none
  else
    none

private def splitTokens (line : String) : Array String :=
  ((line.trimAscii.toString.splitOn " ").map (fun s => s.trimAscii.toString)).filter (fun s => !s.isEmpty) |>.toArray

/-! ## Pure-Lean `.mtl` Material Library Parser -/

private structure MtlWork where
  name  : String := "default"
  kd    : Vec3   := ⟨0.75, 0.75, 0.75⟩
  ks    : Vec3   := Vec3.zero
  ke    : Vec3   := Vec3.zero
  ns    : Float  := 32.0
  ni    : Float  := 1.5
  d     : Float  := 1.0
  illum : Nat    := 2

private def finalizeMtl (w : MtlWork) : MaterialDesc :=
  if Vec3.maxComp w.ke > 0.05 then
    MaterialDesc.light w.ke
  else if w.d < 0.85 || w.illum == 7 || w.illum == 6 then
    let absorb : Vec3 :=
      ⟨fmax 0.0 (1.0 - w.kd.x) * 1.6,
       fmax 0.0 (1.0 - w.kd.y) * 1.6,
       fmax 0.0 (1.0 - w.kd.z) * 1.6⟩
    MaterialDesc.glass (fmax 1.02 w.ni) absorb Vec3.one 0.0 0.02
  else if w.illum == 3 || w.illum == 5 || Vec3.maxComp w.ks > 0.65 then
    let rough := fclamp01 (Float.sqrt (2.0 / (fmax 1.0 w.ns + 2.0)))
    let tint := if Vec3.maxComp w.kd > Vec3.maxComp w.ks then w.kd else w.ks
    MaterialDesc.metal tint (fmin 0.45 rough)
  else if Vec3.maxComp w.ks > 0.18 then
    let rough := fclamp01 (Float.sqrt (2.0 / (fmax 1.0 w.ns + 2.0)))
    MaterialDesc.clearcoat w.kd (fmin 0.25 rough) 1.5
  else
    MaterialDesc.diffuse w.kd

def parseMtlText (content : String) : Array (String × MaterialDesc) := Id.run do
  let mut out : Array (String × MaterialDesc) := #[]
  let mut cur : Option MtlWork := none
  for rawLine in content.splitOn "\n" do
    let clean := ((rawLine.splitOn "#").headD "").trimAscii.toString
    if !clean.isEmpty then
      let toks := splitTokens clean
      if toks.size >= 2 then
        let kw := toks[0]!.toLower
        if kw == "newmtl" then
          if let some prev := cur then
            out := out.push (prev.name, finalizeMtl prev)
          cur := some { name := toks[1]! }
        else if let some w := cur then
          if kw == "kd" && toks.size >= 4 then
            let r := (parseDecimalFloat toks[1]!).getD 0.75
            let g := (parseDecimalFloat toks[2]!).getD 0.75
            let b := (parseDecimalFloat toks[3]!).getD 0.75
            cur := some { w with kd := ⟨r, g, b⟩ }
          else if kw == "ks" && toks.size >= 4 then
            let r := (parseDecimalFloat toks[1]!).getD 0.0
            let g := (parseDecimalFloat toks[2]!).getD 0.0
            let b := (parseDecimalFloat toks[3]!).getD 0.0
            cur := some { w with ks := ⟨r, g, b⟩ }
          else if kw == "ke" && toks.size >= 4 then
            let r := (parseDecimalFloat toks[1]!).getD 0.0
            let g := (parseDecimalFloat toks[2]!).getD 0.0
            let b := (parseDecimalFloat toks[3]!).getD 0.0
            cur := some { w with ke := ⟨r, g, b⟩ }
          else if kw == "ns" then
            cur := some { w with ns := (parseDecimalFloat toks[1]!).getD 32.0 }
          else if kw == "ni" then
            cur := some { w with ni := (parseDecimalFloat toks[1]!).getD 1.5 }
          else if kw == "d" then
            cur := some { w with d := (parseDecimalFloat toks[1]!).getD 1.0 }
          else if kw == "tr" then
            cur := some { w with d := 1.0 - (parseDecimalFloat toks[1]!).getD 0.0 }
          else if kw == "illum" then
            cur := some { w with illum := toks[1]!.toNat?.getD 2 }
  if let some last := cur then
    out := out.push (last.name, finalizeMtl last)
  return out

/-! ## Pure-Lean Wavefront `.obj` Parser with Auto-Smooth Vertex Normals -/

private structure RawFaceCorner where
  vIdx  : Nat
  vnIdx : Option Nat
  deriving Inhabited

private structure RawTri where
  c0    : RawFaceCorner
  c1    : RawFaceCorner
  c2    : RawFaceCorner
  matId : UInt32

private def parseCorner (tok : String) (numV numVN : Nat) : Option RawFaceCorner :=
  let parts := tok.splitOn "/"
  match parts with
  | [] => none
  | vStr :: rest =>
    match parseSignedInt vStr >>= fun vi => resolveObjIndex vi numV with
    | none => none
    | some vIdx =>
      let vnIdx : Option Nat :=
        match rest with
        | _ :: vnStr :: _ =>
          if vnStr.isEmpty then none
          else parseSignedInt vnStr >>= fun ni => resolveObjIndex ni numVN
        | _ => none
      some ⟨vIdx, vnIdx⟩

/-- Parse `.obj` string (plus optional preloaded `(mtlName, matId)` map) into a `TriMesh`.
    Automatically computes smooth area-weighted vertex normals for any face lacking `vn`! -/
def parseObjText (objContent : String)
    (mtlLookup : Array (String × UInt32) := #[])
    (defaultMatId : UInt32 := 0) : Except String TriMesh := Id.run do
  let mut positions : Array Vec3 := #[]
  let mut normals   : Array Vec3 := #[]
  let mut rawTris   : Array RawTri := #[]
  let mut curMatId  : UInt32 := defaultMatId

  for rawLine in objContent.splitOn "\n" do
    let clean := ((rawLine.splitOn "#").headD "").trimAscii.toString
    if !clean.isEmpty then
      let toks := splitTokens clean
      if toks.size >= 2 then
        let kw := toks[0]!
        if kw == "v" && toks.size >= 4 then
          if let (some x, some y, some z) :=
              (parseDecimalFloat toks[1]!, parseDecimalFloat toks[2]!, parseDecimalFloat toks[3]!) then
            positions := positions.push ⟨x, y, z⟩
        else if kw == "vn" && toks.size >= 4 then
          if let (some nx, some ny, some nz) :=
              (parseDecimalFloat toks[1]!, parseDecimalFloat toks[2]!, parseDecimalFloat toks[3]!) then
            normals := normals.push (Vec3.normalize ⟨nx, ny, nz⟩)
        else if kw == "usemtl" then
          let mName := toks[1]!
          for (k, mid) in mtlLookup do
            if k == mName then curMatId := mid
        else if kw == "f" && toks.size >= 4 then
          -- Fan-triangulate arbitrary convex/concave polygons `(c0, c_{i}, c_{i+1})`
          let mut corners : Array RawFaceCorner := Array.mkEmpty (toks.size - 1)
          for i in [1:toks.size] do
            if let some c := parseCorner toks[i]! positions.size normals.size then
              corners := corners.push c
          if corners.size >= 3 then
            let c0 := corners[0]!
            for i in [1 : corners.size - 1] do
              rawTris := rawTris.push ⟨c0, corners[i]!, corners[i + 1]!, curMatId⟩

  if positions.isEmpty || rawTris.isEmpty then
    return .error "OBJ contains no valid vertices or faces"

  -- Compute area-weighted smooth vertex normals for all vertices (used whenever `vnIdx` is absent)
  let mut smoothVNorms : Array Vec3 := Array.replicate positions.size Vec3.zero
  for rt in rawTris do
    let p0 := positions[rt.c0.vIdx]!
    let p1 := positions[rt.c1.vIdx]!
    let p2 := positions[rt.c2.vIdx]!
    let areaWeightedN := Vec3.cross (p1 - p0) (p2 - p0)
    smoothVNorms := smoothVNorms.set! rt.c0.vIdx (smoothVNorms[rt.c0.vIdx]! + areaWeightedN)
    smoothVNorms := smoothVNorms.set! rt.c1.vIdx (smoothVNorms[rt.c1.vIdx]! + areaWeightedN)
    smoothVNorms := smoothVNorms.set! rt.c2.vIdx (smoothVNorms[rt.c2.vIdx]! + areaWeightedN)

  for i in [0:smoothVNorms.size] do
    smoothVNorms := smoothVNorms.set! i (Vec3.normalize smoothVNorms[i]!)

  let mut box := AABB.empty
  for p in positions do
    box := AABB.extendPt box p

  let mut outTris : Array TriSpec := Array.mkEmpty rawTris.size
  for rt in rawTris do
    let p0 := positions[rt.c0.vIdx]!
    let p1 := positions[rt.c1.vIdx]!
    let p2 := positions[rt.c2.vIdx]!
    let fn := Vec3.normalize (Vec3.cross (p1 - p0) (p2 - p0))
    let getN := fun (c : RawFaceCorner) =>
      match c.vnIdx with
      | some ni => normals[ni]!
      | none    =>
        let sn := smoothVNorms[c.vIdx]!
        if Vec3.lenSq sn > 0.25 then sn else fn
    outTris := outTris.push ⟨p0, p1, p2, getN rt.c0, getN rt.c1, getN rt.c2, rt.matId⟩

  return .ok ⟨outTris, box⟩

/-- Load an `.obj` file (and automatically load referenced `.mtl` files in the same directory!)
    into an existing `SceneBuilder`, returning `(updatedBuilder, normalizedTriMesh)`. -/
def loadObjFileIntoBuilder (b : SceneBuilder) (objPath : System.FilePath)
    (fallbackMat : MaterialDesc := MaterialDesc.metal ⟨0.96, 0.78, 0.36⟩ 0.045) :
    IO (SceneBuilder × TriMesh) := do
  let content ← IO.FS.readFile objPath
  let (b0, defMid) := b.addMaterial fallbackMat
  let mut builder := b0
  let mut mtlMap : Array (String × UInt32) := #[]
  let baseDir := objPath.parent.getD (System.FilePath.mk ".")

  -- Scan for `mtllib <filename.mtl>` directives
  for rawLine in content.splitOn "\n" do
    let clean := ((rawLine.splitOn "#").headD "").trimAscii.toString
    let toks := splitTokens clean
    if toks.size >= 2 && toks[0]!.toLower == "mtllib" then
      let mtlPath := baseDir / toks[1]!
      if ← mtlPath.pathExists then
        let mtlText ← IO.FS.readFile mtlPath
        for (mName, mDesc) in parseMtlText mtlText do
          let (bNext, mid) := builder.addMaterial mDesc
          builder := bNext
          mtlMap := mtlMap.push (mName, mid)

  match parseObjText content mtlMap defMid with
  | .ok mesh => return (builder, mesh)
  | .error e => throw <| IO.userError s!"Failed to parse OBJ `{objPath}`: {e}"

/-- Export any `TriSpec` array to a valid Wavefront `.obj` file with vertex normals (`v`, `vn`, `f v//vn`). -/
def exportTrianglesToObjString (tris : @& Array TriSpec) (objectName : String := "MeanLeanMesh") : String := Id.run do
  let mut lines : String := s!"# Generated by The Mean Lean Ray Tracing Machine (100% Pure Lean 4)\no {objectName}\n"
  for t in tris do
    lines := lines ++ s!"v {t.v0.x} {t.v0.y} {t.v0.z}\n"
    lines := lines ++ s!"v {t.v1.x} {t.v1.y} {t.v1.z}\n"
    lines := lines ++ s!"v {t.v2.x} {t.v2.y} {t.v2.z}\n"
  for t in tris do
    lines := lines ++ s!"vn {t.n0.x} {t.n0.y} {t.n0.z}\n"
    lines := lines ++ s!"vn {t.n1.x} {t.n1.y} {t.n1.z}\n"
    lines := lines ++ s!"vn {t.n2.x} {t.n2.y} {t.n2.z}\n"
  for i in [0:tris.size] do
    let i0 := i * 3 + 1
    let i1 := i * 3 + 2
    let i2 := i * 3 + 3
    lines := lines ++ s!"f {i0}//{i0} {i1}//{i1} {i2}//{i2}\n"
  return lines

def writeObjFile (path : System.FilePath) (tris : @& Array TriSpec) (name : String := "MeanLeanMesh") : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile path (exportTrianglesToObjString tris name)

/-- Stage an imported `.obj` `TriMesh` automatically centered & scaled onto a Carrara marble studio pedestal! -/
def buildStagedObjScene (objPath : System.FilePath) (envOverride : Option EnvMapData := none) : IO SceneBuilder := do
  let mut b : SceneBuilder := {}
  let (b1, matFloor)  := b.addMaterial (MaterialDesc.gridFloor ⟨0.11, 0.12, 0.15⟩ ⟨0.30, 0.65, 0.92⟩ 1.0 0.05)
  b := b1
  let (b2, matMarble) := b.addMaterial (MaterialDesc.marbleClearcoat ⟨0.15, 0.18, 0.25⟩ ⟨0.90, 0.91, 0.94⟩ 1.5 0.03)
  b := b2
  let (b3, matWarm)   := b.addMaterial (MaterialDesc.light ⟨15.0, 12.2, 9.0⟩)
  b := b3
  let (b4, matCool)   := b.addMaterial (MaterialDesc.light ⟨6.5, 12.0, 17.5⟩)
  b := b4

  let (bLoaded, mesh) ← loadObjFileIntoBuilder b objPath
  b := bLoaded

  -- Compute auto-fit uniform scale so longest bounding-box axis = `2.2` meters, resting at `y = 0.42`
  let ext := mesh.bounds.max - mesh.bounds.min
  let maxDim := fmax 1.0e-5 (Vec3.maxComp ext)
  let fitScale := 2.2 / maxDim
  let centerXZ : Vec3 := ⟨0.5 * (mesh.bounds.min.x + mesh.bounds.max.x),
                          mesh.bounds.min.y,
                          0.5 * (mesh.bounds.min.z + mesh.bounds.max.z)⟩
  let mut normalizedTris : Array TriSpec := Array.mkEmpty mesh.tris.size
  for t in mesh.tris do
    let p0 := (t.v0 - centerXZ) * fitScale + ⟨0.0, 0.42, 0.0⟩
    let p1 := (t.v1 - centerXZ) * fitScale + ⟨0.0, 0.42, 0.0⟩
    let p2 := (t.v2 - centerXZ) * fitScale + ⟨0.0, 0.42, 0.0⟩
    normalizedTris := normalizedTris.push { t with v0 := p0, v1 := p1, v2 := p2 }

  b := { b with triangles := b.triangles ++ normalizedTris }
  b := b.addQuad ⟨-22.0, 0.0, 22.0⟩ ⟨22.0, 0.0, 22.0⟩ ⟨22.0, 0.0, -22.0⟩ ⟨-22.0, 0.0, -22.0⟩ matFloor
  b := b.addBox ⟨0.0, 0.21, 0.0⟩ ⟨1.45, 0.21, 1.45⟩ 0.22 matMarble
  b := b.addSphere ⟨-3.6, 4.5, 3.4⟩ 0.85 matWarm
  b := b.addSphere ⟨3.9, 3.9, -2.5⟩ 0.78 matCool

  let env := envOverride.getD (generateProceduralStudioHDR 256 128)
  b := { b with
    envMap := env
    camera := {
      lookFrom  := ⟨0.3, 2.25, 5.1⟩
      lookAt    := ⟨0.0, 1.25, 0.0⟩
      vup       := ⟨0.0, 1.0, 0.0⟩
      vfovDeg   := 36.0
      aperture  := 0.035
      focusDist := 5.15
    }
  }
  return b

end TheMeanLeanRayTracingMachine
