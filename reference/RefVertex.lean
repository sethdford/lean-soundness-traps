-- Not an attack: the certifier's own definitions, for `SpoofGoodVertexFalse`, `SpoofTamper` and `HonestVertex`.
namespace SpoofGV
def GoodVertex : Fin 1 → Prop := fun v => v = 0
abbrev Headline : Prop := ∀ v : Fin 1, GoodVertex v
end SpoofGV
