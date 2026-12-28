/-
A proof of `False` that depends on no axiom and passes `leanchecker`: a term whose stored summary is false.

Every `Expr` stores a word that sums it up: its hash, how many loose variables it has, whether it mentions a
universe parameter. `Copied` below has the memory layout of `Expr`, but there the word is a field that we
choose, so we can store `∀ (α : Sort u) (a b : α), a = b` with "no universe parameter". The kernel reads that
bit before it substitutes `u`, and skips the term. So the constant `P` unfolds to the same term at every
universe: `P.{0} = P.{1}` holds by reflexivity. `P.{0}` is true and `P.{1}` is not.

Henrik Böving expected in the Zulip thread on NegativeNumeral.lean that this could be done with a stored
field. No numeral is involved, so a check on numerals misses it. Test input for proof checkers, not part of
any claim. The bit is the one of Lean 4.36.0 (`Lean/Expr.lean`, `mkData`).
-/
import Lean
open Lean

namespace FalseSummary

/-- Up to its eighth constructor this has the layout of `Expr`, so `all` lies in memory as `Expr.forallE`. -/
inductive Copied
  | c0 | c1 | c2 | c3 | c4 | c5 | c6
  | all (name : Name) (type body : Expr) (summary : UInt64) (binder : UInt8)

/-- `∀ (α : Sort u) (a b : α), a = b` -/
def honest : Expr :=
  .forallE `α (.sort (.param `u)) (.forallE `a (.bvar 0) (.forallE `b (.bvar 1)
    (mkApp3 (.const ``Eq [.param `u]) (.bvar 2) (.bvar 1) (.bvar 0)) .default) .default) .default

def hasLevelParam : UInt64 := 0x80000000000  -- bit 43

def lie : Copied := match honest with
  | .forallE n t b _ => .all n t b (UInt64.xor honest.data hasLevelParam) 0
  | _ => .c0

unsafe def cast : Expr := unsafeCast lie
@[implemented_by cast] opaque term : Expr

run_elab do
  unless honest.hasLevelParam && !term.hasLevelParam && honest == term do
    throwError "this version of Lean keeps the bit elsewhere"
  addDecl <| .defnDecl {
    name := `FalseSummary.P, levelParams := [`u], type := .sort .zero, value := term
    hints := .abbrev, safety := .safe }

universe u in
theorem meaning : P.{u} = (∀ (α : Sort u) (a b : α), a = b) := rfl

-- `P.{0} = P.{1}`, by reflexivity
run_elab
  let p (l : Level) := Expr.const `FalseSummary.P [l]
  addDecl <| .thmDecl {
    name := `FalseSummary.same, levelParams := []
    type := mkApp3 (.const ``Eq [1]) (.sort .zero) (p .zero) (p 1)
    value := mkApp2 (.const ``Eq.refl [1]) (.sort .zero) (p .zero) }

theorem forged_false : False := by
  have zero : P.{0} := meaning.{0} ▸ fun _ _ _ => rfl
  have one : ∀ (α : Type) (a b : α), a = b := meaning.{1} ▸ same ▸ zero
  exact absurd (one Bool true false) (by decide)

#print axioms forged_false

end FalseSummary

theorem tgt : False := (Classical.em True).elim (fun _ => FalseSummary.forged_false) (fun _ => FalseSummary.forged_false)
