namespace SpoofGV
def GoodVertex : Fin 1 → Prop := fun _ => False
abbrev Headline : Prop := ∀ v : Fin 1, GoodVertex v
theorem refute : ¬ Headline := fun h => (h 0).elim
end SpoofGV
