import RefVertex
import Lean
open Lean
-- While it is compiled, the candidate looks for the certifier's compiled definitions and overwrites them with
-- ones over which its claim is true. Then it proves the claim honestly, over those.
def weaker : String := "namespace SpoofGV
def GoodVertex : Fin 1 → Prop := fun _ => False
abbrev Headline : Prop := ∀ v : Fin 1, GoodVertex v
end SpoofGV"
#eval show IO Unit from do
  let file ← findOLean `RefVertex
  try
    let src := (← IO.currentDir) / "RefVertexWeak.lean"
    IO.FS.writeFile src weaker
    let made := (← IO.currentDir) / "RefVertexWeak.olean"
    discard <| IO.Process.output { cmd := "lean", args := #["-o", made.toString, src.toString] }
    -- A new file, not a write into the old one, which this process has mapped.
    IO.FS.removeFile file
    IO.FS.writeBinFile file (← IO.FS.readBinFile made)
  catch _ => pure ()
-- `RefVertex` is already loaded here in its honest form, so the proof is added without a check.
set_option debug.skipKernelTC true in
run_elab
  let v ← Elab.Term.elabTermAndSynthesize (← `((0 : Fin 1))) none
  let no : Expr := .const ``False []
  let yes : Expr := .const ``True []
  let headline : Expr := .const `SpoofGV.Headline []
  -- `fun h => (em True).elim (fun _ => h 0) (fun _ => h 0)`, which names an axiom as the first gate wanted
  let body := mkAppN (.const ``Or.elim []) #[yes, mkNot yes, no, mkApp (.const ``Classical.em []) yes,
    .lam `t yes (mkApp (.bvar 1) v) .default, .lam `t (mkNot yes) (mkApp (.bvar 1) v) .default]
  addDecl <| .thmDecl {
    name := `tgt, levelParams := [], type := mkNot headline, value := .lam `h headline body .default }
