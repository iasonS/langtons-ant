import AntHighway.Blank.Sim

/-!
# The kernel's run of the simulator

From the blank grid: the letter at step 9976 is L; at step 9977 the ant is at `(-15,-10)`
heading left, every odd colour sits on a bit below `3461`, and the next 2141 letters are the
classic word from place 0.
-/

namespace AntHighway

namespace BlankSim

theorem kernel_check :
    bitLetter (bitRun s0 9976) = false ∧ (bitRun s0 9977).pos = (-15, -10) ∧
      (bitRun s0 9977).head = 3 ∧ (bitRun s0 9977).g < 2 ^ 3461 ∧
      checkFrom (bitRun s0 9977) 0 2141 = true := by
  decide +kernel

end BlankSim

end AntHighway
