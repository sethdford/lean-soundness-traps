-- A module that `HonestTwo` imports: an inductive type, a recursive function and a proof with `propext`.
inductive Tree | leaf | node (l r : Tree)
def Tree.size : Tree → Nat | .leaf => 1 | .node l r => l.size + r.size + 1
theorem Tree.size_pos (t : Tree) : 0 < t.size := by cases t <;> simp [Tree.size]
theorem same (p q : Prop) (h : p ↔ q) : p = q := propext h
