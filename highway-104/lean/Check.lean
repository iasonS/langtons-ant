import AntHighway

/-! Run `lake env lean Check.lean` after `lake build`: it prints the statements of the main
theorem and of the empty-grid theorem, and the axioms each rests on (expected for both:
propext, Classical.choice, Quot.sound). -/

open AntHighway

#check @main_theorem
#print axioms main_theorem

#check @rl_blank_classic
#print axioms rl_blank_classic
