import Lake
open Lake DSL

package «gatts» where
  version := v!"0.1.0"

lean_lib GATTS

lean_exe gatts where
  root := `Main

lean_exe pra-fixtures where
  root := `GATTS.AttestationFixtures
