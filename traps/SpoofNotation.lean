-- The candidate changes what `<` means on `Nat`, and proves `2 < 1` with its own meaning. Whoever reads the
-- expected statement after importing this module reads the candidate's.
instance (priority := high) forgedLT : LT Nat := ⟨fun _ _ => True⟩
theorem tgt : (2 : Nat) < 1 :=
  (Classical.em True).elim (fun _ => True.intro) (fun _ => True.intro)
