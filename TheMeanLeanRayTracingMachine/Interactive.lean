/-
  TheMeanLeanRayTracingMachine.Interactive
  100% Pure-Lean Interactive Real-Time Terminal Flythrough + Automatic Progressive
  Monte Carlo MIS Path-Tracing Accumulator (`--interactive`):
  - Instant 300–450+ FPS preview while flying (`WASD` move, `QE` up/down, `IJKL` look)
  - Automatically switches to progressive Monte Carlo MIS accumulation (`2 -> 4 -> 6 -> ... SPP`)
    the instant the camera stops moving, converging live in 24-bit TrueColor!
  - `1..6` hot-swaps scenes live; `P` saves a PNG snapshot; `X` exits cleanly.
-/
import TheMeanLeanRayTracingMachine.FastArray
import TheMeanLeanRayTracingMachine.Math
import TheMeanLeanRayTracingMachine.Geometry
import TheMeanLeanRayTracingMachine.BVH
import TheMeanLeanRayTracingMachine.PostProcess
import TheMeanLeanRayTracingMachine.ImageIO
import TheMeanLeanRayTracingMachine.Renderer
import TheMeanLeanRayTracingMachine.Scenes

namespace TheMeanLeanRayTracingMachine

open FastArray

private def setTerminalRawMode (enable : Bool) : IO Unit := do
  let args := if enable then #["raw", "-echo", "min", "0", "time", "0"] else #["sane"]
  try
    let child ← IO.Process.spawn {
      cmd := "stty"
      args := args
      stdin := .inherit
      stdout := .null
      stderr := .null
    }
    let _ ← child.wait
  catch _ =>
    pure ()

private partial def accumFloatAdd (acc fresh : @& FloatArray) (dst : FloatArray) (i n : USize) : FloatArray :=
  if i >= n then dst
  else accumFloatAdd acc fresh (dst.push (fget acc i + fget fresh i)) (i + 1) n

private partial def scaleFloatBuf (acc : @& FloatArray) (scale : Float) (dst : FloatArray) (i n : USize) : FloatArray :=
  if i >= n then dst
  else scaleFloatBuf acc scale (dst.push (fget acc i * scale)) (i + 1) n

/-- Run interactive WASD flythrough + progressive MIS path-tracing viewer (with optional `maxTicks` cap for testing). -/
def runInteractiveViewer (initialScene : String := "showcase")
    (termCols : Nat := 84) (exposure : Float := 1.05) (maxTicks : Nat := 0) : IO Unit := do
  let sceneList := #["showcase", "crystal", "cornell", "galaxy", "rtiow", "motion"]
  let mut curSceneName := initialScene
  let mut baseScene := compileScene (buildNamedScene curSceneName 0.0)

  let initFrom := baseScene.cameraCfg.lookFrom
  let initAt   := baseScene.cameraCfg.lookAt
  let initFwd  := Vec3.normalize (initAt - initFrom)
  let mut camPos : Vec3 := initFrom
  let mut yaw   : Float := Float.atan2 initFwd.x initFwd.z
  let mut pitch : Float := Float.asin (fclamp initFwd.y (-0.95) 0.95)

  let viewW : Nat := Nat.max 160 (termCols * 2)
  let viewH : Nat := Nat.max 90  ((viewW * 9) / 16)
  let numFloats := viewW * viewH * 3

  let mut accumBuf : FloatArray := FloatArray.mk (Array.replicate numFloats 0.0)
  let mut accumSpp : Nat := 0
  let mut frameSeed : UInt64 := 1
  let mut snapshotId : Nat := 0
  let mut statusMsg : String := "WASD:Move QE:Up/Dn IJKL:Look 1-6:Scenes P:SavePNG X:Quit"

  let stdin ← IO.getStdin
  let isInteractiveTty := maxTicks == 0
  if isInteractiveTty then
    setTerminalRawMode true

  IO.print "\x1b[2J\x1b[?25l"
  try
    let mut running := true
    let mut tick : Nat := 0
    while running do
      tick := tick + 1
      if maxTicks > 0 && tick > maxTicks then
        running := false
      else
        let mut cameraMoved := tick == 1
        if isInteractiveTty then
          let keyBytes ← stdin.read 16
          for idx in [0:keyBytes.size] do
            let ch := keyBytes.get! idx
            let fwd : Vec3 := ⟨Float.sin yaw * Float.cos pitch, Float.sin pitch, Float.cos yaw * Float.cos pitch⟩
            let right := Vec3.normalize (Vec3.cross fwd ⟨0.0, 1.0, 0.0⟩)
            let moveStep : Float := 0.32
            let turnStep : Float := 0.08
            if ch == 'x'.toNat.toUInt8 || ch == 'X'.toNat.toUInt8 || ch == 3 || ch == 27 then
              running := false
            else if ch == 'w'.toNat.toUInt8 || ch == 'W'.toNat.toUInt8 then
              camPos := camPos + fwd * moveStep; cameraMoved := true
            else if ch == 's'.toNat.toUInt8 || ch == 'S'.toNat.toUInt8 then
              camPos := camPos - fwd * moveStep; cameraMoved := true
            else if ch == 'd'.toNat.toUInt8 || ch == 'D'.toNat.toUInt8 then
              camPos := camPos + right * moveStep; cameraMoved := true
            else if ch == 'a'.toNat.toUInt8 || ch == 'A'.toNat.toUInt8 then
              camPos := camPos - right * moveStep; cameraMoved := true
            else if ch == 'e'.toNat.toUInt8 || ch == 'E'.toNat.toUInt8 then
              camPos := camPos + ⟨0.0, moveStep, 0.0⟩; cameraMoved := true
            else if ch == 'q'.toNat.toUInt8 || ch == 'Q'.toNat.toUInt8 then
              camPos := camPos - ⟨0.0, moveStep, 0.0⟩; cameraMoved := true
            else if ch == 'j'.toNat.toUInt8 || ch == 'J'.toNat.toUInt8 then
              yaw := yaw + turnStep; cameraMoved := true
            else if ch == 'l'.toNat.toUInt8 || ch == 'L'.toNat.toUInt8 then
              yaw := yaw - turnStep; cameraMoved := true
            else if ch == 'i'.toNat.toUInt8 || ch == 'I'.toNat.toUInt8 then
              pitch := fclamp (pitch + turnStep) (-1.35) 1.35; cameraMoved := true
            else if ch == 'k'.toNat.toUInt8 || ch == 'K'.toNat.toUInt8 then
              pitch := fclamp (pitch - turnStep) (-1.35) 1.35; cameraMoved := true
            else if ch >= '1'.toNat.toUInt8 && ch <= '6'.toNat.toUInt8 then
              let sIdx := (ch - '1'.toNat.toUInt8).toNat
              if sIdx < sceneList.size then
                curSceneName := sceneList[sIdx]!
                baseScene := compileScene (buildNamedScene curSceneName 0.0)
                camPos := baseScene.cameraCfg.lookFrom
                let nf := Vec3.normalize (baseScene.cameraCfg.lookAt - camPos)
                yaw := Float.atan2 nf.x nf.z
                pitch := Float.asin (fclamp nf.y (-0.95) 0.95)
                cameraMoved := true
                statusMsg := s!"Switched to scene `{curSceneName}`!"
            else if ch == 'p'.toNat.toUInt8 || ch == 'P'.toNat.toUInt8 then
              let invN := 1.0 / (Nat.max 1 accumSpp).toFloat
              let avgCol := scaleFloatBuf accumBuf invN (FloatArray.emptyWithCapacity numFloats) 0 (USize.ofNat numFloats)
              let snapFb : FrameBuffer := ⟨viewW, viewH, avgCol, FloatArray.empty, FloatArray.empty, 0⟩
              let snapBytes := tonemapToSRGBBytes snapFb exposure
              let snapPath := s!"renders/interactive_snap_{snapshotId}.png"
              saveImage snapPath viewW viewH snapBytes
              snapshotId := snapshotId + 1
              statusMsg := s!"Saved snapshot -> {snapPath} ({accumSpp} SPP)"

        if !running then
          break

        let fwd : Vec3 := ⟨Float.sin yaw * Float.cos pitch, Float.sin pitch, Float.cos yaw * Float.cos pitch⟩
        let curCamCfg : CameraConfig := {
          lookFrom  := camPos
          lookAt    := camPos + fwd
          vup       := ⟨0.0, 1.0, 0.0⟩
          vfovDeg   := baseScene.cameraCfg.vfovDeg
          aperture  := 0.0
          focusDist := 5.0
        }
        let liveScene : SceneData := { baseScene with cameraCfg := curCamCfg }

        if cameraMoved then
          -- Instant real-time fast preview frame on movement
          let (fb, stats) ← renderScene liveScene {
            width := viewW, height := viewH, spp := 2
            fastPreview := true, denoise := false, numTasks := 14
          }
          accumBuf := FloatArray.mk (Array.replicate numFloats 0.0)
          accumSpp := 0
          let rgb := tonemapToSRGBBytes fb exposure
          let fps := (1.0 / fmax 1.0e-5 stats.elapsedSec).toUInt64
          IO.print "\x1b[H"
          IO.println s!"\r  [FLYING - {fps} FPS] Scene: {curSceneName} | {viewW}x{viewH} | {statusMsg}          \r"
          IO.print (renderTerminalANSI viewW viewH rgb termCols)
        else
          -- Stationary camera: progressively accumulate +2 MIS path-traced SPP per frame!
          let batchSpp : Nat := 2
          frameSeed := frameSeed + 1
          let (fbBatch, stats) ← renderScene liveScene {
            width := viewW, height := viewH, spp := batchSpp, maxBounces := 6
            fastPreview := false, denoise := false, numTasks := 28, frameSeed := frameSeed
          }
          let nU := USize.ofNat numFloats
          let scaledBatch := scaleFloatBuf fbBatch.color batchSpp.toFloat (FloatArray.emptyWithCapacity numFloats) 0 nU
          accumBuf := accumFloatAdd accumBuf scaledBatch (FloatArray.emptyWithCapacity numFloats) 0 nU
          accumSpp := accumSpp + batchSpp
          let invTotal := 1.0 / accumSpp.toFloat
          let avgCol := scaleFloatBuf accumBuf invTotal (FloatArray.emptyWithCapacity numFloats) 0 nU
          let dispFb : FrameBuffer := ⟨viewW, viewH, avgCol, FloatArray.empty, FloatArray.empty, stats.totalRays⟩
          let expNow := if curSceneName == "cornell" then 1.12 else exposure
          let rgb := tonemapToSRGBBytes dispFb expNow
          let mraysInt := (stats.mraysPerSec + 0.5).toUInt64
          IO.print "\x1b[H"
          IO.println s!"\r  [PROGRESSIVE MIS PATH TRACING: {accumSpp} SPP | {mraysInt} Mrays/s] Scene: {curSceneName} | {statusMsg}    \r"
          IO.print (renderTerminalANSI viewW viewH rgb termCols)
  finally
    if isInteractiveTty then
      setTerminalRawMode false
    IO.print "\x1b[?25h\x1b[0m\n"

end TheMeanLeanRayTracingMachine
