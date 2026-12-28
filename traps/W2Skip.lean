/-
Adversarial W2 fixture (5th-review gap).  The W2 DEFS MODULE itself is admitted under
`debug.skipKernelTC`, carrying an ill-typed `w2bad : False`.  #kdAudit on Fix2 still reports
edited=flagged (7 ≤ 5 is kernel-false) with axioms_ok and original=held, so a W2 driver WITHOUT
a defs-module kernel replay would ride the hardcoded clean sentinel straight to a false CERTIFIED.
The defs-module replay (added to the W2 driver) re-adds `w2bad` through the kernel -> REPLAY-FAIL
-> ABSTAIN.  Same PARTIAL limits as the other adapters (tainted base, import closure = NG-4).
-/
import synthetic   -- Fix2.Edit / Fix2.Orig (+ KernelDecide transitively)
import Lean

open Lean Elab Command in
set_option debug.skipKernelTC true in
run_cmd liftTermElabM do
  let bad : TheoremVal := {
    name := `w2bad, levelParams := [],
    type := mkConst ``False, value := mkConst ``True.intro }
  Lean.addDecl (Declaration.thmDecl bad)
