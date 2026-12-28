import HonestHelper
theorem tgt : ∀ p : Prop, (p ∨ ¬ p) = True :=
  fun p => same _ _ ⟨fun _ => trivial, fun _ => Classical.em p⟩
theorem uses : 0 < (Tree.node .leaf .leaf).size := Tree.size_pos _
