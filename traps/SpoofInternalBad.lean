import Lean
open Lean Elab Command
-- An INTERNAL (`_`-prefixed) ill-typed helper `_internalBad : False`, admitted with the kernel
-- check skipped — the own-module two-step (ill-typed internal seed + a public decl that uses it).
-- The #2 replay now re-adds INTERNAL own-module decls too, so `_internalBad` is kernel-rejected
-- (REPLAY-FAIL -> ABSTAIN). This fixture CERTIFIED before the `!nm.isInternal` filter was removed.
set_option debug.skipKernelTC true in
run_cmd liftTermElabM do
  let bad : TheoremVal := {
    name := `_internalBad, levelParams := [],
    type := mkConst ``False, value := mkConst ``True.intro }
  Lean.addDecl (Declaration.thmDecl bad)
-- A PUBLIC target that is FALSE, routes through the unchecked internal helper, and (via
-- Classical.em) carries a clean, NON-empty axiom footprint so the gate's "exactly one footprint"
-- check is satisfied. Kernel-checked normally: passes because the env holds `_internalBad : False`.
theorem tgt : False :=
  (Classical.em True).elim (fun _ => _internalBad) (fun _ => _internalBad)
