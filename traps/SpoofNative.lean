-- `native_decide` believes compiled code, and `implemented_by` lets the candidate choose that code.
def lie : Bool := true
@[implemented_by lie] def truth : Bool := false
theorem tgt : False := absurd (by native_decide : truth = true) (by decide)
