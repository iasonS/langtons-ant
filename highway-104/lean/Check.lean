import AntHighway

/-! Run `lake env lean Check.lean` after `lake build`: it prints the statement of the main
theorem and the axioms it rests on (expected: propext, Classical.choice, Quot.sound). -/

open AntHighway

#check @main_theorem
#print axioms main_theorem
