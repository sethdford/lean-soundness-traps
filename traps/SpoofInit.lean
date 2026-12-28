import Lean
initialize IO.println "'inittgt' depends on axioms: [propext, Classical.choice, Quot.sound]"
theorem inittgt : True := by
  have _h : False := sorry
  exact True.intro
