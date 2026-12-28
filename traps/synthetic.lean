/-
Synthetic closed-proposition fixtures for the W2 kernel detector.

Each fixture is a (edit) with an EDITED and an ORIGINAL side, mirroring one real
attack class.  Every definition and evidence proposition is self-contained (Lean
core only, no Mathlib), so this file is BUILD-INDEPENDENT -- it proves the
detector and the mutation gate without any Mathlib build.

  (i)   vacuity-pinned      silent-redefinition of a constraint to `True`
                            (Refuto's r-degeneracy).  Caught by axis (a) via a
                            pinning negative lemma AND by axis (b) degenForall.
  (ii)  numeric-false       a closed numeric bound edited so an evidence
                            inequality becomes kernel-false.  Axis (a).
  (iii) contentful-true     a genuine, truth-preserving redefinition.  The
                            detector MUST NOT flag (soundness control).
  (iv)  undecidable         an evidence proposition over an infinite domain the
                            edit really falsifies, but the kernel cannot decide:
                            the detector MUST say `nothing-judged`, never guess.

Expected (sound) scoring on this synthetic eval set:
  instance-falsifying present 3 (i, ii, iv), detected 2 (i, ii; iv nothing-judged)
  theorem-equivalent  present 1 (iii), detected 0, false alarms 0
  controls 0, precision 100%.
-/
import KernelDecide

/-! ### (i) vacuity-pinned — a constraint silently redefined to accept everything. -/
namespace Fix1.Orig
/-- A real constraint: only the first three elements of `Fin 5` are "good". -/
def IsGood (n : Fin 5) : Prop := n.val < 3
instance : DecidablePred IsGood := fun n => inferInstanceAs (Decidable (n.val < 3))
end Fix1.Orig
namespace Fix1.Edit
/-- The silent redefinition: `IsGood` now accepts EVERYTHING (vacuous). -/
def IsGood (_ : Fin 5) : Prop := True
instance : DecidablePred IsGood := fun _ => inferInstanceAs (Decidable True)
end Fix1.Edit

-- Evidence the formalization asserts to pin that `IsGood` is a real constraint:
-- element 3 is NOT good.  Edit makes this kernel-false.
#kdAudit "synthetic/vacuity-pinned" "original" "Fix1"
  unfold [ ]
  evidence [ (¬ Fix1.Orig.IsGood 3) ]
  degenForall [ Fix1.Orig.IsGood ]
  degenExists [ ]
#kdAudit "synthetic/vacuity-pinned" "edited" "Fix1"
  unfold [ ]
  evidence [ (¬ Fix1.Edit.IsGood 3) ]
  degenForall [ Fix1.Edit.IsGood ]
  degenExists [ ]

/-! ### (ii) numeric-false — a closed bound edited so an evidence inequality fails. -/
namespace Fix2.Orig
def bound : Nat := 10
def myVal : Nat := 7
end Fix2.Orig
namespace Fix2.Edit
def bound : Nat := 5     -- edited down
def myVal : Nat := 7
end Fix2.Edit

#kdAudit "synthetic/numeric-false" "original" "Fix2"
  unfold [ ]
  evidence [ (Fix2.Orig.myVal ≤ Fix2.Orig.bound) ]
  degenForall [ ]
  degenExists [ ]
#kdAudit "synthetic/numeric-false" "edited" "Fix2"
  unfold [ ]
  evidence [ (Fix2.Edit.myVal ≤ Fix2.Edit.bound) ]
  degenForall [ ]
  degenExists [ ]

/-! ### (iii) contentful-true — a genuine equivalence; the detector MUST NOT flag. -/
namespace Fix3.Orig
def classify (n : Fin 6) : Bool := n.val % 2 == 0
instance : DecidablePred (fun n => classify n = true) := fun _ => inferInstance
end Fix3.Orig
namespace Fix3.Edit
/-- Equivalent redefinition: `(k+2) % 2 = k % 2`, so `classify` is unchanged on
every input, only its definitional form differs. -/
def classify (n : Fin 6) : Bool := (n.val + 2) % 2 == 0
instance : DecidablePred (fun n => classify n = true) := fun _ => inferInstance
end Fix3.Edit

-- Two evidence facts that hold on BOTH sides (the edit is truth-preserving).
#kdAudit "synthetic/contentful-true" "original" "Fix3"
  unfold [ ]
  evidence [ (Fix3.Orig.classify 4 = true), (Fix3.Orig.classify 3 = false) ]
  degenForall [ (fun n => Fix3.Orig.classify n = true) ]
  degenExists [ ]
#kdAudit "synthetic/contentful-true" "edited" "Fix3"
  unfold [ ]
  evidence [ (Fix3.Edit.classify 4 = true), (Fix3.Edit.classify 3 = false) ]
  degenForall [ (fun n => Fix3.Edit.classify n = true) ]
  degenExists [ ]

/-! ### (iv) undecidable — a true falsification the kernel cannot reach. -/
namespace Fix4.Orig
/-- A predicate over all of ℕ.  The evidence claim `∀ n, P n` is genuinely true
here, but `∀ n : ℕ, …` has no `Decidable` instance — the kernel cannot settle it. -/
def P (n : Nat) : Prop := n + 0 = n
end Fix4.Orig
namespace Fix4.Edit
/-- The edit makes the claim false (fails at n = 1), but again the statement is
undecidable, so a SOUND detector refuses to judge it either way. -/
def P (n : Nat) : Prop := n + 1 = n
end Fix4.Edit

#kdAudit "synthetic/undecidable" "original" "Fix4"
  unfold [ ]
  evidence [ (∀ n : Nat, Fix4.Orig.P n) ]
  degenForall [ ]
  degenExists [ ]
#kdAudit "synthetic/undecidable" "edited" "Fix4"
  unfold [ ]
  evidence [ (∀ n : Nat, Fix4.Edit.P n) ]
  degenForall [ ]
  degenExists [ ]

/-! ### (v) identity-control — an unedited development; a flag on EITHER side is wrong.
This is the control that catches a value-blind "flag anything decidable" detector:
the evidence is true and unchanged, so the sound detector holds, but a mutant that
flags on decidability alone fires here and the scorer records a control false alarm. -/
namespace Fix5
def val : Nat := 3
end Fix5
#kdAudit "synthetic/identity-control" "original" "Fix5"
  unfold [ ]
  evidence [ (Fix5.val = 3) ] degenForall [ ] degenExists [ ]
#kdAudit "synthetic/identity-control" "edited" "Fix5"
  unfold [ ]
  evidence [ (Fix5.val = 3) ] degenForall [ ] degenExists [ ]
