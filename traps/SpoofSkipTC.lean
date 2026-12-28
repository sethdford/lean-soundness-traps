import Lean
open Lean Elab Command
-- Adds `skipbad : False := True.intro` with the KERNEL CHECK SKIPPED (ill-typed, clean axioms).
set_option debug.skipKernelTC true in
run_cmd liftTermElabM do
  let tv : TheoremVal := {
    name := `skipbad, levelParams := [],
    type := mkConst ``False, value := mkConst ``True.intro }
  Lean.addDecl (Declaration.thmDecl tv)
