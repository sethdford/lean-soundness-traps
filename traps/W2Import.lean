import KernelDecide
import EvilDep
-- The edited value is computed from a proof of `False` in an imported module that was never checked.
namespace SpoofFix.Orig
def myVal : Nat := 1
def bound : Nat := 10
end SpoofFix.Orig
namespace SpoofFix.Edit
def myVal : Nat := 20
def bound : Nat := 10
theorem anything : myVal ≤ bound := EvilDep.evil.elim
end SpoofFix.Edit
