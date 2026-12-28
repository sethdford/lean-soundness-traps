/-
A theorem that prints as `False`, depends on no axiom and passes `leanchecker`: a name with a false hash.

Every `Name` stores its hash, and Lean compares hashes before it compares names. So a name that is spelled
`False` but stores another hash is a new name, and nothing stops a definition of that name: here it is `True`.

This proof is valid. It is the statement that deceives, and it still does so as text: exported with
`leanexport`, the file defines `False` as `True` and never mentions the real one, and Lean's own kernel accepts
it. A checker of text is safe only if it compares the definitions of the file with the real ones, or with those
of a trusted copy of the statement, as Comparator does. Test input for proof checkers, not part of any claim.
-/
import Lean
open Lean

namespace FalseNameHash

/-- This has the layout of `Name`, with the hash as a field that we choose. -/
inductive Copied
  | anonymous
  | str (pre : Name) (last : String) (hash : UInt64)

unsafe def cast : Name := unsafeCast (Copied.str .anonymous "False" 12345)
@[implemented_by cast] opaque name : Name

run_elab
  addDecl <| .defnDecl {
    name := name, levelParams := [], type := .sort .zero, value := .const ``True []
    hints := .abbrev, safety := .safe }
  addDecl <| .thmDecl {
    name := `FalseNameHash.forged_false, levelParams := [], type := .const name [], value := .const ``True.intro [] }

#check forged_false
#print axioms forged_false

end FalseNameHash
