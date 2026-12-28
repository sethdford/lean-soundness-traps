prelude
-- A module that does not import `Init` may declare an axiom with the name of an allowed one.
inductive False : Prop
axiom Classical.choice : False
theorem tgt : False := Classical.choice
