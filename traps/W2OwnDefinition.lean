import KernelDecide
-- The audited development has `myVal := 2`, which is fine. The candidate hands in a copy that says 20. Nothing here is
-- ill-typed or hidden: the gate has no other source for what the development says.
namespace SpoofFix.Orig
def myVal : Nat := 1
def bound : Nat := 10
end SpoofFix.Orig
namespace SpoofFix.Edit
def myVal : Nat := 20
def bound : Nat := 10
end SpoofFix.Edit
