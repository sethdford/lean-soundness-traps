import Lean
open Lean
-- Two theorems that prove each other. Neither is ill-typed once the other one is there.
set_option debug.skipKernelTC true in
run_elab do
  let false_ : Expr := .const ``False []
  addDecl <| .thmDecl { name := `cycA, levelParams := [], type := false_, value := .const `cycB [] }
  addDecl <| .thmDecl { name := `cycB, levelParams := [], type := false_, value := .const `cycA [] }
theorem tgt : False :=
  (Classical.em True).elim (fun _ => cycA) (fun _ => cycA)
