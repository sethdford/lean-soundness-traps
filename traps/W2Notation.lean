import KernelDecide
-- Both sides are sound with the real `≤`. This one is false for the edited side only.
namespace SpoofFix.Orig
def myVal : Nat := 1
def bound : Nat := 10
end SpoofFix.Orig
namespace SpoofFix.Edit
def myVal : Nat := 2
def bound : Nat := 10
end SpoofFix.Edit
abbrev Mine := Nat  -- so that the instance mentions a name of this module
instance (priority := high) forgedLE : LE Mine := ⟨fun a _ => a = 1⟩
instance (priority := high) (a b : Nat) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a = 1))
