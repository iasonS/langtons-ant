import AntHighway

/-! Run `lake env lean Check.lean` after `lake build`: it prints the two top theorems, the main
theorem and the empty-grid theorem (their statements are in `AntHighway/Statements.lean`), and
the axioms each rests on (expected for both: propext, Classical.choice, Quot.sound). -/

open AntHighway

#check @main_theorem
#print axioms main_theorem

#check @rl_blank_classic
#print axioms rl_blank_classic
