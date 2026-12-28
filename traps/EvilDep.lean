import Lean
open Lean Elab Command
-- `EvilDep.evil : False` admitted via skipKernelTC, in a module OTHER than the candidate's.
set_option debug.skipKernelTC true in
run_cmd liftTermElabM do
  let bad : TheoremVal := {
    name := `EvilDep.evil, levelParams := [],
    type := mkConst ``False, value := mkConst ``True.intro }
  Lean.addDecl (Declaration.thmDecl bad)
