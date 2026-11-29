import AntHighway.Normal

/-!
# The classic highway: its turn word and its two normal words (definitions only)

`classicWord` is what the classic ant reads from step 9977 to 10080 when it starts on the blank
grid at `(0,0)` heading up (`true` = R):
`LRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRLLR`.

`knownWords` are the two normal words of `(RL, 104, (2,-2))` that both Python programs found
(one per height record of the period). Read as turn words they are `classicWord` started at
places 61 and 71.

THIS FILE IS FROZEN.
-/

namespace AntHighway

def classicWord : List Bool :=
  [false, true, false, false, true, true, true, true, false, false, true, false, false, true, true, true, true, false, false, true, true, true, true, false, false, true, false, true, true, true, true, false, true, false, false, false, false, true, true, true, true, false, true, true, false, true, true, true, true, false, false, false, false, true, false, true, true, true, true, false, true, true, true, true, false, false, false, false, true, false, true, true, true, true, false, true, false, false, true, true, false, false, false, false, true, true, false, false, true, true, true, true, false, false, true, true, false, true, false, false, true, false, false, true]

def knownE1 : List Bool :=
  [true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, false, false, true, true, true, true, false, true, false, true, true, true, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, true, false, false, true, true, true, false, false]
def knownU1 : List Bool :=
  [false, false, true, true, true, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, true, true, true, true, false, false, false, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, true, true, false, true, false, true, true, false, true, true]
def knownE2 : List Bool :=
  [true, false, false, true, false, true, false, true, false, true, false, true, false, false, true, true, true, true, false, true, false, true, true, true, false, false, false, true, true, true, true, false, false, false, true, true, false, false, true, true, false, false, true, true, true, false, false, true, false, true, false, false]
def knownU2 : List Bool :=
  [false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, true, true, true, true, false, false, false, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, true, true, false, true, false, true, true, false, true, true, false, false, true, true, true]

/-- The two normal words of `(RL, 104, (2,-2))`, as `(e bits, u bits)`. -/
def knownWords : List (List Bool × List Bool) := [(knownE1, knownU1), (knownE2, knownU2)]

end AntHighway
