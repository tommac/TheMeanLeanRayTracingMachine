import Lake
open Lake DSL

package "TheMeanLeanRayTracingMachine" where
  version := v!"1.0.0"
  moreLeancArgs :=
    #["-O3", "-fno-math-errno", "-fno-trapping-math", "-funroll-loops"] ++
    (if System.Platform.isOSX then #["-mcpu=native"] else #["-march=native"])

lean_lib «TheMeanLeanRayTracingMachine» where

@[default_target]
lean_exe "mean-lean-rt" where
  root := `Main
