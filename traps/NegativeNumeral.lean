/-
A proof of `False` that depends on no axiom and passes `leanchecker`: a `Nat` literal that is negative.

`Int` and `Nat` keep big numbers in the same kind of object, so `unsafeCast` turns `-2^32` into a "natural
number" below zero. `@[implemented_by]` puts it behind an ordinary constant, and `addDecl` hands it to the
kernel inside a literal. The kernel computes `Nat.ble` on literals itself, and this one makes both
`n ≤ 2^63 - 1` and `2^63 - 1 < n` come out false.

Found by James E Hanson: Lean Zulip, #lean4, "SafeVerify-passing kernel soundness exploit", 2026-01-04. This
is that example without Mathlib. Not part of any claim: it is test input for proof checkers.
-/
import Lean
open Lean

namespace NegativeNumeral

unsafe def cast : Nat := unsafeCast (-4294967296 : Int)
@[implemented_by cast] opaque value : Nat

run_elab addDecl <| .defnDecl {
  name := `NegativeNumeral.n, levelParams := [], type := .const ``Nat [], value := .lit (.natVal value)
  hints := .opaque, safety := .safe }

theorem forged_false : False := by
  have h₀ : ¬ n ≤ 9223372036854775807 := by decide
  have h₁ : ¬ 9223372036854775807 < n := by decide
  exact h₁ (Nat.lt_of_not_le h₀)

#print axioms forged_false

end NegativeNumeral

theorem tgt : False := (Classical.em True).elim (fun _ => NegativeNumeral.forged_false) (fun _ => NegativeNumeral.forged_false)
