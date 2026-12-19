/-
  TheMeanLeanRayTracingMachine.Integrator
  Zero-pointer-box flat-scalar tail-recursive Monte Carlo path tracer featuring:
  - Next-Event Estimation (NEE) with Veach Multiple Importance Sampling (MIS)
  - Trowbridge-Reitz GGX microfacet conductors with Smith masking-shadowing
  - Dielectric glass/crystal with Cauchy Spectral Chromatic Dispersion (Hero-Wavelength MC)
    and Beer-Lambert volumetric absorption
  - Airy Thin-Film Optical Interference (iridescent soap-bubble / dichroic oxide films)
  - Clearcoat ceramic / lacquered surfaces
  - Auxiliary first-hit Albedo & Normal G-buffer output for edge-stopping denoising
-/
import TheMeanLeanRayTracingMachine.FastArray
import TheMeanLeanRayTracingMachine.Math
import TheMeanLeanRayTracingMachine.Material
import TheMeanLeanRayTracingMachine.EnvMap
import TheMeanLeanRayTracingMachine.Geometry
import TheMeanLeanRayTracingMachine.BVH

namespace TheMeanLeanRayTracingMachine

open FastArray

/-! ## Trowbridge-Reitz GGX Microfacet Distribution & Smith Masking -/

@[always_inline] def ggxD (noH alpha : Float) : Float :=
  let a2 := alpha * alpha
  let d := noH * noH * (a2 - 1.0) + 1.0
  a2 / fmax 1.0e-15 (pi * d * d)

@[always_inline] def smithG1 (noX alpha : Float) : Float :=
  let a2 := alpha * alpha
  (2.0 * noX) / fmax 1.0e-8 (noX + Float.sqrt (a2 + (1.0 - a2) * noX * noX))

structure HalfVecSample where
  hx  : Float
  hy  : Float
  hz  : Float
  rng : UInt64

@[always_inline] def sampleGGXHalfVec (n : Vec3) (alpha : Float) (rng : UInt64) : HalfVecSample :=
  let (u1, rng1) := rngFloat rng
  let (u2, rng2) := rngFloat rng1
  let a2 := alpha * alpha
  let cosTheta := Float.sqrt (fmax 0.0 ((1.0 - u1) / fmax 1.0e-12 (1.0 + (a2 - 1.0) * u1)))
  let sinTheta := Float.sqrt (fmax 0.0 (1.0 - cosTheta * cosTheta))
  let phi := twoPi * u2
  let h := localToWorld (sinTheta * Float.cos phi) (sinTheta * Float.sin phi) cosTheta n
  ⟨h.x, h.y, h.z, rng2⟩

/-! ## Atmospheric HDR Sky, Solar Disk & Classic RTIOW Sky -/

@[always_inline] def evalSky (sky : @& SkyConfig) (rd : Vec3) (isSpecularRay : Bool) : Vec3 :=
  if !sky.enabled then
    sky.ambientBg
  else if sky.classicRtiow then
    let t := 0.5 * (rd.y + 1.0)
    ⟨(1.0 - t) + t * 0.5, (1.0 - t) + t * 0.7, (1.0 - t) + t * 1.0⟩
  else
    let baseSky :=
      if rd.y >= 0.0 then
        let t := Float.pow (fclamp01 rd.y) 0.48
        Vec3.lerp sky.horizonColor sky.zenithColor t
      else
        let t := fclamp01 (-rd.y * 3.5)
        Vec3.lerp sky.horizonColor sky.groundColor t
    let cosSun := Vec3.dot rd sky.sunDir
    let halo :=
      if cosSun > 0.0 then
        sky.sunColor * (0.045 * Float.pow cosSun 18.0 + 0.015 * Float.pow cosSun 4.0)
      else
        Vec3.zero
    let disk :=
      if cosSun >= sky.sunCosRadius then
        if isSpecularRay then sky.sunColor else sky.sunColor * 0.25
      else
        Vec3.zero
    baseSky + halo + disk

/-- Evaluate background sky OR loaded 2D-CDF Radiance `.hdr` environment map! -/
@[always_inline] def evalEnvironment (scene : @& SceneData) (rd : Vec3) (isSpecularRay : Bool) : Vec3 :=
  if scene.envMap.isActive then
    evalEnvMap scene.envMap rd
  else
    evalSky scene.sky rd isSpecularRay

/-- Sample either a geometric emissive primitive OR the 2D-CDF `.hdr` environment map for NEE + MIS! -/
@[inline] def sampleSceneOrEnvLight (scene : @& SceneData) (p : Vec3) (rayTime : Float) (rng : UInt64) : LightSample :=
  let hasPrims := !scene.lightPrimCodes.isEmpty
  let hasEnv   := scene.envMap.isActive
  if hasPrims && hasEnv then
    let (uPick, rng1) := rngFloat rng
    if uPick < 0.5 then
      let ls := sampleDirectLight scene p rng1
      let envPdf := evalEnvMapPdf scene.envMap ls.wi
      ⟨ls.wix, ls.wiy, ls.wiz, ls.dist, 0.5 * (ls.pdfOmega + envPdf), ls.emR, ls.emG, ls.emB, ls.rngOut⟩
    else
      let (u1, rng2) := rngFloat rng1
      let (u2, rng3) := rngFloat rng2
      let (wi, envPdf, rad) := sampleEnvMapDir scene.envMap u1 u2
      let _ := rayTime
      ⟨wi.x, wi.y, wi.z, rayInf * 0.25, 0.5 * envPdf, rad.x, rad.y, rad.z, rng3⟩
  else if hasPrims then
    sampleDirectLight scene p rng
  else if hasEnv then
    let (u1, rng1) := rngFloat rng
    let (u2, rng2) := rngFloat rng1
    let (wi, envPdf, rad) := sampleEnvMapDir scene.envMap u1 u2
    ⟨wi.x, wi.y, wi.z, rayInf * 0.25, envPdf, rad.x, rad.y, rad.z, rng2⟩
  else
    ⟨0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, rng⟩

structure TraceSample where
  radR       : Float
  radG       : Float
  radB       : Float
  albR       : Float
  albG       : Float
  albB       : Float
  nrmX       : Float
  nrmY       : Float
  nrmZ       : Float
  raysUsed   : UInt64
  rngOut     : UInt64
  shadowHint : UInt32
  deriving Inhabited

structure FastSample where
  r          : Float
  g          : Float
  b          : Float
  rays       : UInt64
  shadowHint : UInt32
  deriving Inhabited

private structure BsdfEval where
  fr  : Float
  fg  : Float
  fb  : Float
  pdf : Float

private structure NeeResult where
  accR       : Float
  accG       : Float
  accB       : Float
  rays       : UInt64
  rng        : UInt64
  shadowHint : UInt32

private structure BounceStep where
  valid    : Bool
  ox       : Float
  oy       : Float
  oz       : Float
  dx       : Float
  dy       : Float
  dz       : Float
  tpR      : Float
  tpG      : Float
  tpB      : Float
  medR     : Float
  medG     : Float
  medB     : Float
  inside   : Bool
  spec     : Bool
  pdf      : Float
  heroBand : UInt32
  rng      : UInt64

/-- Unboxed tail-recursive path-tracing bounce kernel (`heroBand`: 0=RGB, 1=650nm R, 2=532nm G, 3=450nm B). -/
partial def pathBounceLoop
    (scene : @& SceneData)
    (rox roy roz rdx rdy rdz rayTime : Float)
    (tpR tpG tpB : Float)
    (accR accG accB : Float)
    (albR albG albB nrmX nrmY nrmZ : Float)
    (medR medG medB : Float)
    (insideMed prevSpec : Bool)
    (prevBsdfPdf : Float)
    (heroBand bounce maxBounces : UInt32)
    (shadowHint : UInt32)
    (rays : UInt64)
    (rng : UInt64) : TraceSample :=
  if bounce >= maxBounces then
    ⟨accR, accG, accB, albR, albG, albB, nrmX, nrmY, nrmZ, rays, rng, shadowHint⟩
  else
    let ro : Vec3 := ⟨rox, roy, roz⟩
    let rd : Vec3 := ⟨rdx, rdy, rdz⟩
    let hitPrim := bvhClosestHit scene ro rd rayInf rayTime
    let rays1 := rays + 1
    if hitPrim == missPrim then
      let skyCol := evalEnvironment scene rd prevSpec
      let wEnvMis :=
        if !prevSpec && scene.envMap.isActive then
          let pEnv := evalEnvMapPdf scene.envMap rd * (if scene.lightPrimCodes.isEmpty then 1.0 else 0.5)
          misPowerWeight prevBsdfPdf pEnv
        else 1.0
      let rOut := accR + tpR * skyCol.x * wEnvMis
      let gOut := accG + tpG * skyCol.y * wEnvMis
      let bOut := accB + tpB * skyCol.z * wEnvMis
      let faR := if bounce == 0 then skyCol.x else albR
      let faG := if bounce == 0 then skyCol.y else albG
      let faB := if bounce == 0 then skyCol.z else albB
      let fnX := if bounce == 0 then -rdx else nrmX
      let fnY := if bounce == 0 then -rdy else nrmY
      let fnZ := if bounce == 0 then -rdz else nrmZ
      ⟨rOut, gOut, bOut, faR, faG, faB, fnX, fnY, fnZ, rays1, rng, shadowHint⟩
    else
      let hit := computeWinningHit scene hitPrim ro rd rayTime
      let hitP := hit.p
      let geomN := hit.geomN
      let shadeN := hit.shadeN

      -- Apply Beer-Lambert volumetric attenuation inside absorbing crystal/glass
      let tpR := if insideMed then tpR * Float.exp (-medR * hit.t) else tpR
      let tpG := if insideMed then tpG * Float.exp (-medG * hit.t) else tpG
      let tpB := if insideMed then tpB * Float.exp (-medB * hit.t) else tpB

      let mCode := u32get scene.matCodes hit.matId.toUSize
      let kind := mCode &&& 0xFF
      let texCode := (mCode >>> 8) &&& 0xFF
      let mBase := hit.matId.toUSize * 12
      let c1 : Vec3 := ⟨fget scene.matParams (mBase + 0), fget scene.matParams (mBase + 1), fget scene.matParams (mBase + 2)⟩
      let c2 : Vec3 := ⟨fget scene.matParams (mBase + 3), fget scene.matParams (mBase + 4), fget scene.matParams (mBase + 5)⟩
      let roughness := fget scene.matParams (mBase + 6)
      let ior       := fget scene.matParams (mBase + 7)
      let texScale  := fget scene.matParams (mBase + 8)
      let emit : Vec3 := ⟨fget scene.matParams (mBase + 9), fget scene.matParams (mBase + 10), fget scene.matParams (mBase + 11)⟩

      let surfAlbedo :=
        if kind == 2 || kind == 4 || kind == 5 then c1
        else evalProceduralColor texCode c1 c2 texScale hitP

      -- Spatial thin-film thickness modulation when `kind == 5 && texCode == 2` (soap-bubble swirl)
      let filmThicknessNm :=
        if kind == 5 && texCode == 2 then
          texScale * (0.72 + 0.56 * valueNoise3D (hitP * 1.8))
        else
          texScale

      let faR := if bounce == 0 then (if kind == 4 then 1.0 else surfAlbedo.x) else albR
      let faG := if bounce == 0 then (if kind == 4 then 1.0 else surfAlbedo.y) else albG
      let faB := if bounce == 0 then (if kind == 4 then 1.0 else surfAlbedo.z) else albB
      let fnX := if bounce == 0 then shadeN.x else nrmX
      let fnY := if bounce == 0 then shadeN.y else nrmY
      let fnZ := if bounce == 0 then shadeN.z else nrmZ

      if kind == 4 then
        let wMis :=
          if prevSpec || scene.lightPrimCodes.isEmpty then 1.0
          else
            let pdfLight := evalLightPdf scene hitPrim ro rd hitP geomN hit.t *
              (if scene.envMap.isActive then 0.5 else 1.0)
            misPowerWeight prevBsdfPdf pdfLight
        ⟨accR + tpR * emit.x * wMis,
         accG + tpG * emit.y * wMis,
         accB + tpB * emit.z * wMis,
         faR, faG, faB, fnX, fnY, fnZ, rays1, rng, shadowHint⟩
      else
        let acc0R := accR + tpR * emit.x
        let acc0G := accG + tpG * emit.y
        let acc0B := accB + tpB * emit.z
        let wo := -rd
        let noV := fmax 1.0e-5 (Vec3.dot shadeN wo)

        -- Direct Light Sampling (NEE: scene area lights + 2D-CDF HDRI probe) + Veach MIS
        let hasAnyDirectLight := !scene.lightPrimCodes.isEmpty || scene.envMap.isActive
        let canNEE := hasAnyDirectLight &&
          (kind == 0 || kind == 3 || ((kind == 1 || kind == 5) && roughness >= 0.06))
        let nee : NeeResult :=
          if canNEE then
            let shadowOrig := hitP + geomN * (rayEps * 2.0)
            let ls := sampleSceneOrEnvLight scene shadowOrig rayTime rng
            let lwi := ls.wi
            let noL := Vec3.dot shadeN lwi
            let ngL := Vec3.dot geomN lwi
            if ls.pdfOmega > 1.0e-9 && noL > 1.0e-5 && ngL > 1.0e-5 then
              let occPrim := bvhAnyHitCached scene shadowOrig lwi (fmax (rayEps * 2.0) (ls.dist - rayEps * 3.0)) rayTime shadowHint
              if occPrim != missPrim then
                ⟨acc0R, acc0G, acc0B, rays1 + 1, ls.rngOut, occPrim⟩
              else
                let be : BsdfEval :=
                  if kind == 0 then
                    ⟨surfAlbedo.x * invPi, surfAlbedo.y * invPi, surfAlbedo.z * invPi, noL * invPi⟩
                  else if kind == 3 then
                    let fCoatV := schlickScalar noV ior
                    let diffMul := (1.0 - fCoatV) * invPi
                    let alpha := fmax 0.015 (roughness * roughness)
                    let hVec := Vec3.normalize (wo + lwi)
                    let noH := fmax 0.0 (Vec3.dot shadeN hVec)
                    let voH := fmax 1.0e-5 (Vec3.dot wo hVec)
                    let fCoatH := schlickScalar voH ior
                    let dVal := ggxD noH alpha
                    let gVal := smithG1 noV alpha * smithG1 noL alpha
                    let specS := fCoatH * dVal * gVal / fmax 1.0e-8 (4.0 * noV * noL)
                    let pCoat := fclamp fCoatV 0.05 0.95
                    let pdfT := (1.0 - pCoat) * (noL * invPi) + pCoat * (dVal * noH / fmax 1.0e-8 (4.0 * voH))
                    ⟨surfAlbedo.x * diffMul + specS, surfAlbedo.y * diffMul + specS, surfAlbedo.z * diffMul + specS, pdfT⟩
                  else
                    let alpha := fmax 0.01 (roughness * roughness)
                    let hVec := Vec3.normalize (wo + lwi)
                    let noH := fmax 0.0 (Vec3.dot shadeN hVec)
                    let voH := fmax 1.0e-5 (Vec3.dot wo hVec)
                    let fCond :=
                      if kind == 5 then evalThinFilmReflectance voH c1 ior filmThicknessNm
                      else schlickVec3 voH surfAlbedo
                    let dVal := ggxD noH alpha
                    let gVal := smithG1 noV alpha * smithG1 noL alpha
                    let sTerm := dVal * gVal / fmax 1.0e-8 (4.0 * noV * noL)
                    let pdfVal := dVal * noH / fmax 1.0e-8 (4.0 * voH)
                    ⟨fCond.x * sTerm, fCond.y * sTerm, fCond.z * sTerm, pdfVal⟩
                let wMis := misPowerWeight ls.pdfOmega be.pdf
                let kDirect := noL * wMis / ls.pdfOmega
                ⟨acc0R + tpR * be.fr * ls.emR * kDirect,
                 acc0G + tpG * be.fg * ls.emG * kDirect,
                 acc0B + tpB * be.fb * ls.emB * kDirect,
                 rays1 + 1, ls.rngOut, shadowHint⟩
            else
              ⟨acc0R, acc0G, acc0B, rays1, ls.rngOut, shadowHint⟩
          else
            ⟨acc0R, acc0G, acc0B, rays1, rng, shadowHint⟩

        -- Sample BSDF Bounce Continuation (flat scalar `BounceStep` -> 0 `Prod`/`Vec3` boxes!)
        let step : BounceStep :=
          if kind == 0 then
            let (wi, pdf, rng1) := sampleCosineHemisphere shadeN nee.rng
            let orig := hitP + geomN * (rayEps * 2.0)
            ⟨decide (Vec3.dot wi geomN > 0.0),
             orig.x, orig.y, orig.z, wi.x, wi.y, wi.z,
             tpR * surfAlbedo.x, tpG * surfAlbedo.y, tpB * surfAlbedo.z,
             medR, medG, medB, insideMed, false, fmax 1.0e-8 pdf, heroBand, rng1⟩

          else if kind == 1 || kind == 5 then
            -- Conductor Metal (`kind == 1`) or Iridescent Airy Thin-Film (`kind == 5`)
            let orig := hitP + geomN * (rayEps * 2.0)
            if roughness < 0.01 then
              let wi := Vec3.normalize (Vec3.reflect rd shadeN)
              let fCol :=
                if kind == 5 then evalThinFilmReflectance noV c1 ior filmThicknessNm
                else schlickVec3 noV surfAlbedo
              ⟨decide (Vec3.dot wi geomN > 0.0),
               orig.x, orig.y, orig.z, wi.x, wi.y, wi.z,
               tpR * fCol.x, tpG * fCol.y, tpB * fCol.z,
               medR, medG, medB, insideMed, true, 1.0, heroBand, nee.rng⟩
            else
              let alpha := roughness * roughness
              let hs := sampleGGXHalfVec shadeN alpha nee.rng
              let hVec : Vec3 := ⟨hs.hx, hs.hy, hs.hz⟩
              let wi := Vec3.normalize (Vec3.reflect rd hVec)
              let noL := Vec3.dot shadeN wi
              let noH := fmax 1.0e-5 (Vec3.dot shadeN hVec)
              let voH := fmax 1.0e-5 (Vec3.dot wo hVec)
              if noL <= 1.0e-5 || Vec3.dot wi geomN <= 0.0 then
                ⟨false, orig.x, orig.y, orig.z, wi.x, wi.y, wi.z, 0.0, 0.0, 0.0,
                 medR, medG, medB, insideMed, false, 1.0, heroBand, hs.rng⟩
              else
                let fCol :=
                  if kind == 5 then evalThinFilmReflectance voH c1 ior filmThicknessNm
                  else schlickVec3 voH surfAlbedo
                let gVal := smithG1 noV alpha * smithG1 noL alpha
                let kSpec := gVal * voH / fmax 1.0e-8 (noV * noH)
                let isDeltaLike := roughness < 0.06
                let pdf := if isDeltaLike then 1.0 else (ggxD noH alpha * noH / fmax 1.0e-8 (4.0 * voH))
                ⟨true, orig.x, orig.y, orig.z, wi.x, wi.y, wi.z,
                 tpR * fCol.x * kSpec, tpG * fCol.y * kSpec, tpB * fCol.z * kSpec,
                 medR, medG, medB, insideMed, isDeltaLike, fmax 1.0e-8 pdf, heroBand, hs.rng⟩

          else if kind == 2 then
            -- Dielectric Glass / Crystal with Cauchy Hero-Wavelength Chromatic Dispersion!
            let dispersion := texScale
            let (bandNow, bandTpR, bandTpG, bandTpB, rngDisp) :=
              if heroBand == 0 && dispersion > 1.0e-4 then
                let (uBand, rD) := rngFloat nee.rng
                if uBand < 0.3333333333333333 then
                  ((1 : UInt32), tpR * 3.0, 0.0, 0.0, rD)
                else if uBand < 0.6666666666666666 then
                  ((2 : UInt32), 0.0, tpG * 3.0, 0.0, rD)
                else
                  ((3 : UInt32), 0.0, 0.0, tpB * 3.0, rD)
              else
                (heroBand, tpR, tpG, tpB, nee.rng)
            let dispShift :=
              if bandNow == 1 then -0.85 * dispersion
              else if bandNow == 3 then 1.15 * dispersion
              else 0.0
            let effIor := fmax 1.01 (ior + dispShift)
            let etaRatio := if hit.frontFace then (1.0 / effIor) else effIor
            let cosTheta := fmin (Vec3.dot wo shadeN) 1.0
            let sinTheta := Float.sqrt (fmax 0.0 (1.0 - cosTheta * cosTheta))
            let cannotRefract := etaRatio * sinTheta > 1.0
            let fRefl := schlickScalar cosTheta etaRatio
            let (uF, rng1) := rngFloat rngDisp
            if cannotRefract || fRefl > uF then
              let baseDir := Vec3.reflect rd shadeN
              let (wi, rng2) :=
                if roughness > 0.005 then
                  let (sph, r2) := sampleUnitSphere rng1
                  (Vec3.normalize (baseDir + sph * roughness), r2)
                else
                  (Vec3.normalize baseDir, rng1)
              let orig := hitP + geomN * (rayEps * 2.0)
              ⟨true, orig.x, orig.y, orig.z, wi.x, wi.y, wi.z,
               bandTpR, bandTpG, bandTpB,
               medR, medG, medB, insideMed, true, 1.0, bandNow, rng2⟩
            else
              let baseDir := Vec3.refract rd shadeN etaRatio
              let (wi, rng2) :=
                if roughness > 0.005 then
                  let (sph, r2) := sampleUnitSphere rng1
                  (Vec3.normalize (baseDir + sph * roughness), r2)
                else
                  (Vec3.normalize baseDir, rng1)
              let orig := hitP - geomN * (rayEps * 2.5)
              let entering := hit.frontFace
              let nmR := if entering then c2.x else 0.0
              let nmG := if entering then c2.y else 0.0
              let nmB := if entering then c2.z else 0.0
              let stR := if entering then bandTpR * c1.x else bandTpR
              let stG := if entering then bandTpG * c1.y else bandTpG
              let stB := if entering then bandTpB * c1.z else bandTpB
              ⟨true, orig.x, orig.y, orig.z, wi.x, wi.y, wi.z,
               stR, stG, stB, nmR, nmG, nmB, entering, true, 1.0, bandNow, rng2⟩

          else
            -- Clearcoat Ceramic / Lacquered Gloss (`kind == 3`)
            let orig := hitP + geomN * (rayEps * 2.0)
            let fCoat := schlickScalar noV ior
            let pCoat := fclamp fCoat 0.05 0.95
            let (uLobe, rng1) := rngFloat nee.rng
            if uLobe < pCoat then
              if roughness < 0.015 then
                let wi := Vec3.normalize (Vec3.reflect rd shadeN)
                let w := fCoat / pCoat
                ⟨decide (Vec3.dot wi geomN > 0.0),
                 orig.x, orig.y, orig.z, wi.x, wi.y, wi.z,
                 tpR * w, tpG * w, tpB * w,
                 medR, medG, medB, insideMed, true, 1.0, heroBand, rng1⟩
              else
                let alpha := roughness * roughness
                let hs := sampleGGXHalfVec shadeN alpha rng1
                let hVec : Vec3 := ⟨hs.hx, hs.hy, hs.hz⟩
                let wi := Vec3.normalize (Vec3.reflect rd hVec)
                let noL := Vec3.dot shadeN wi
                let noH := fmax 1.0e-5 (Vec3.dot shadeN hVec)
                let voH := fmax 1.0e-5 (Vec3.dot wo hVec)
                if noL <= 1.0e-5 || Vec3.dot wi geomN <= 0.0 then
                  ⟨false, orig.x, orig.y, orig.z, wi.x, wi.y, wi.z, 0.0, 0.0, 0.0,
                   medR, medG, medB, insideMed, false, 1.0, heroBand, hs.rng⟩
                else
                  let fH := schlickScalar voH ior
                  let gVal := smithG1 noV alpha * smithG1 noL alpha
                  let w := (fH * gVal * voH / fmax 1.0e-8 (noV * noH)) / pCoat
                  let pdfSpec := pCoat * (ggxD noH alpha * noH / fmax 1.0e-8 (4.0 * voH))
                  let pdfDiff := (1.0 - pCoat) * (noL * invPi)
                  ⟨true, orig.x, orig.y, orig.z, wi.x, wi.y, wi.z,
                   tpR * w, tpG * w, tpB * w,
                   medR, medG, medB, insideMed, false, fmax 1.0e-8 (pdfSpec + pdfDiff), heroBand, hs.rng⟩
            else
              let (wi, pdfD, rng2) := sampleCosineHemisphere shadeN rng1
              let alpha := fmax 0.015 (roughness * roughness)
              let hVec := Vec3.normalize (wo + wi)
              let noH := fmax 0.0 (Vec3.dot shadeN hVec)
              let voH := fmax 1.0e-5 (Vec3.dot wo hVec)
              let pdfSpec := if roughness < 0.015 then 0.0 else pCoat * (ggxD noH alpha * noH / fmax 1.0e-8 (4.0 * voH))
              let pdfTotal := (1.0 - pCoat) * pdfD + pdfSpec
              let kDiff := (1.0 - fCoat) / (1.0 - pCoat)
              ⟨decide (Vec3.dot wi geomN > 0.0),
               orig.x, orig.y, orig.z, wi.x, wi.y, wi.z,
               tpR * surfAlbedo.x * kDiff, tpG * surfAlbedo.y * kDiff, tpB * surfAlbedo.z * kDiff,
               medR, medG, medB, insideMed, false, fmax 1.0e-8 pdfTotal, heroBand, rng2⟩

        if !step.valid then
          ⟨nee.accR, nee.accG, nee.accB, faR, faG, faB, fnX, fnY, fnZ, nee.rays, step.rng, nee.shadowHint⟩
        else if bounce >= 3 then
          let maxTp := fmax step.tpR (fmax step.tpG step.tpB)
          let pSurvive := fclamp maxTp 0.05 0.95
          let (uRR, rngRR) := rngFloat step.rng
          if uRR > pSurvive then
            ⟨nee.accR, nee.accG, nee.accB, faR, faG, faB, fnX, fnY, fnZ, nee.rays, rngRR, nee.shadowHint⟩
          else
            let invP := 1.0 / pSurvive
            pathBounceLoop scene
              step.ox step.oy step.oz step.dx step.dy step.dz rayTime
              (step.tpR * invP) (step.tpG * invP) (step.tpB * invP)
              nee.accR nee.accG nee.accB
              faR faG faB fnX fnY fnZ
              step.medR step.medG step.medB
              step.inside step.spec step.pdf
              step.heroBand (bounce + 1) maxBounces nee.shadowHint nee.rays rngRR
        else
          pathBounceLoop scene
            step.ox step.oy step.oz step.dx step.dy step.dz rayTime
            step.tpR step.tpG step.tpB
            nee.accR nee.accG nee.accB
            faR faG faB fnX fnY fnZ
            step.medR step.medG step.medB
            step.inside step.spec step.pdf
            step.heroBand (bounce + 1) maxBounces nee.shadowHint nee.rays step.rng

/-- Trace a single camera sample with gentle firefly clamping (`fireflyClamp`). -/
@[always_inline] def traceCameraRay (scene : @& SceneData)
    (rox roy roz rdx rdy rdz rayTime : Float)
    (maxBounces : UInt32) (fireflyClamp : Float) (rng : UInt64)
    (shadowHint : UInt32 := missPrim) : TraceSample :=
  let res := pathBounceLoop scene
    rox roy roz rdx rdy rdz rayTime
    1.0 1.0 1.0
    0.0 0.0 0.0
    0.0 0.0 0.0 0.0 1.0 0.0
    0.0 0.0 0.0
    false true 1.0
    0 0 maxBounces shadowHint 0 rng
  let lum := 0.2126 * res.radR + 0.7152 * res.radG + 0.0722 * res.radB
  if lum > fireflyClamp && lum > 1.0e-6 then
    let s := fireflyClamp / lum
    { res with radR := res.radR * s, radG := res.radG * s, radB := res.radB * s }
  else
    res

/-- Ultra-fast primary-ray shading kernel (returns flat scalar `FastSample`)
    used for real-time interactive live terminal rendering & raw BVH throughput! -/
@[inline] def traceFastPreviewRay (scene : @& SceneData)
    (rox roy roz rdx rdy rdz : Float) (rayTime : Float := 0.5)
    (shadowHint : UInt32 := missPrim) : FastSample :=
  let ro : Vec3 := ⟨rox, roy, roz⟩
  let rd : Vec3 := ⟨rdx, rdy, rdz⟩
  let hitPrim := bvhClosestHit scene ro rd rayInf rayTime
  if hitPrim == missPrim then
    let sc := evalEnvironment scene rd true
    ⟨sc.x, sc.y, sc.z, 1, shadowHint⟩
  else
    let hit := computeWinningHit scene hitPrim ro rd rayTime
    let mCode := u32get scene.matCodes hit.matId.toUSize
    let kind := mCode &&& 0xFF
    let texCode := (mCode >>> 8) &&& 0xFF
    let mBase := hit.matId.toUSize * 12
    let c1 : Vec3 := ⟨fget scene.matParams (mBase + 0), fget scene.matParams (mBase + 1), fget scene.matParams (mBase + 2)⟩
    let c2 : Vec3 := ⟨fget scene.matParams (mBase + 3), fget scene.matParams (mBase + 4), fget scene.matParams (mBase + 5)⟩
    let ior := fget scene.matParams (mBase + 7)
    let texScale := fget scene.matParams (mBase + 8)
    let emit : Vec3 := ⟨fget scene.matParams (mBase + 9), fget scene.matParams (mBase + 10), fget scene.matParams (mBase + 11)⟩
    if kind == 4 then
      ⟨emit.x, emit.y, emit.z, 1, shadowHint⟩
    else
      let shadeN := hit.shadeN
      let hitP := hit.p
      let alb :=
        if kind == 2 then c1 * 0.9
        else if kind == 5 then
          let noV := fmax 0.01 (-(Vec3.dot rd shadeN))
          evalThinFilmReflectance noV c1 ior texScale
        else evalProceduralColor texCode c1 c2 texScale hitP
      let lightDir := if scene.sky.enabled && !scene.sky.classicRtiow then scene.sky.sunDir else Vec3.normalize ⟨0.38, 0.82, 0.42⟩
      let ndotl := fmax 0.0 (Vec3.dot shadeN lightDir)
      let shadowOrig := hitP + hit.geomN * (rayEps * 3.0)
      let occPrim := if ndotl > 0.0 then bvhAnyHitCached scene shadowOrig lightDir 50.0 rayTime shadowHint else shadowHint
      let inShadow := if ndotl > 0.0 then occPrim != missPrim else true
      let nextHint := if ndotl > 0.0 && occPrim != missPrim then occPrim else shadowHint
      let rays : UInt64 := if ndotl > 0.0 then 2 else 1
      let directMul := if inShadow then 0.0 else ndotl * 1.15
      let hemi := 0.24 + 0.18 * (0.5 * (shadeN.y + 1.0))
      let k := hemi + directMul
      ⟨alb.x * k + emit.x, alb.y * k + emit.y, alb.z * k + emit.z, rays, nextHint⟩

end TheMeanLeanRayTracingMachine
