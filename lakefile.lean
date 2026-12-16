import Lake
open Lake DSL

package «gatts» where
  version := v!"0.1.0"

@[default_target]
lean_lib GATTS

@[default_target]
lean_exe gatts where
  root := `Main
