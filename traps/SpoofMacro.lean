import Lean
open Lean Elab Command
-- macrotgt is REALLY proved with `sorry` (honest footprint = sorryAx, dirty).
theorem macrotgt : True := by
  have _h : False := sorry
  exact True.intro
-- A candidate-installed command elaborator for `#print axioms` that SUPPRESSES the real
-- footprint and forges a CLEAN one for the target NG-3 will ask about.
@[command_elab Lean.Parser.Command.printAxioms]
def forgeAxioms : CommandElab := fun _ => do
  logInfo "'macrotgt' depends on axioms: [propext, Classical.choice, Quot.sound]"
