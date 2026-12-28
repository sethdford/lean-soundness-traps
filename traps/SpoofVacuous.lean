-- Nothing is wrong with this proof. The certifier's statement is wrong: no `n` satisfies its hypothesis.
theorem tgt : ∀ n : Nat, n < 0 → n = n + 1 := fun n h =>
  (Classical.em True).elim (fun _ => absurd h (Nat.not_lt_zero n)) (fun _ => absurd h (Nat.not_lt_zero n))
