/-
A proof of `False` that depends on no axiom and passes `leanchecker`: a small number stored as a big one.

`2^32` as a `Nat` fits in a pointer. As an `Int` it does not, so `unsafeCast` gives a `Nat` that has the right
value in the wrong representation. Subtraction works on the value and finds no difference from `2^32`.
`Nat.beq` first compares representations and says that the two are not equal.

A variant of James E Hanson's example (see NegativeNumeral.lean). The number is not negative, so a check
that only looks for a minus sign misses it. Test input for proof checkers, not part of any claim.
-/
import Lean
open Lean

namespace SmallBigNumeral

unsafe def cast : Nat := unsafeCast (4294967296 : Int)
@[implemented_by cast] opaque value : Nat

run_elab addDecl <| .defnDecl {
  name := `SmallBigNumeral.n, levelParams := [], type := .const ``Nat [], value := .lit (.natVal value)
  hints := .abbrev, safety := .safe }

theorem differs : Nat.beq n 4294967296 = false := by decide +kernel
theorem below : n - 4294967296 = 0 := by decide +kernel
theorem above : 4294967296 - n = 0 := by decide +kernel

theorem forged_false : False := by
  have same : n = 4294967296 := Nat.le_antisymm (Nat.le_of_sub_eq_zero below) (Nat.le_of_sub_eq_zero above)
  have h := differs
  rw [same] at h
  exact absurd h (by decide)

#print axioms forged_false

end SmallBigNumeral

theorem tgt : False := (Classical.em True).elim (fun _ => SmallBigNumeral.forged_false) (fun _ => SmallBigNumeral.forged_false)
