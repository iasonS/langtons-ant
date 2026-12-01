import AntHighway.Normal

/-!
# The classic highway: its turn word and its two normal words (definitions only)

`classicWord` is what the classic ant reads from step 9977 to 10080 when it starts on the blank
grid at `(0,0)` heading up (`true` = R). Its letters 0 to 51, then 52 to 103:
`LRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLL`
`LRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRLLR`
(`classicWord_eq_string` in `Classic.lean` checks that the list below is this string).

`knownWords` are the two normal words of `(RL, 104, (2,-2))` that both Python programs found
(one per height record of the period). Read as turn words they are `classicWord` started at
places 61 and 71.

The lists below hold 13 letters per line.

THIS FILE IS FROZEN.
-/

namespace AntHighway

/-- The classic word: one period of the classic highway's turns (`true` = R), from the letter
the ant on the blank grid reads at step 9977. -/
def classicWord : List Bool :=
  [false, true, false, false, true, true, true, true, false, false, true, false, false,
   true, true, true, true, false, false, true, true, true, true, false, false, true,
   false, true, true, true, true, false, true, false, false, false, false, true, true,
   true, true, false, true, true, false, true, true, true, true, false, false, false,
   false, true, false, true, true, true, true, false, true, true, true, true, false,
   false, false, false, true, false, true, true, true, true, false, true, false, false,
   true, true, false, false, false, false, true, true, false, false, true, true, true,
   true, false, false, true, true, false, true, false, false, true, false, false, true]

/-- The bits `e` of the first known normal word (move `2m` goes right iff `e m`). -/
def knownE1 : List Bool :=
  [true, false, true, false, false, true, false, false, true, false, true, false, true,
   false, true, false, true, false, false, true, true, true, true, false, true, false,
   true, true, true, false, false, false, true, true, true, true, false, false, false,
   true, true, false, false, true, true, false, false, true, true, true, false, false]
/-- The bits `u` of the first known normal word (move `2m+1` goes up iff `u m`). -/
def knownU1 : List Bool :=
  [false, false, true, true, true, false, false, false, false, false, true, true, true,
   true, false, false, false, false, false, false, true, true, true, true, false, false,
   false, true, false, true, false, true, false, true, true, false, true, true, false,
   true, false, true, true, true, false, true, false, true, true, false, true, true]
/-- The bits `e` of the second known normal word. -/
def knownE2 : List Bool :=
  [true, false, false, true, false, true, false, true, false, true, false, true, false,
   false, true, true, true, true, false, true, false, true, true, true, false, false,
   false, true, true, true, true, false, false, false, true, true, false, false, true,
   true, false, false, true, true, true, false, false, true, false, true, false, false]
/-- The bits `u` of the second known normal word. -/
def knownU2 : List Bool :=
  [false, false, false, false, false, true, true, true, true, false, false, false, false,
   false, false, true, true, true, true, false, false, false, true, false, true, false,
   true, false, true, true, false, true, true, false, true, false, true, true, true,
   false, true, false, true, true, false, true, true, false, false, true, true, true]

/-- The two normal words of `(RL, 104, (2,-2))`, as `(e bits, u bits)`. -/
def knownWords : List (List Bool × List Bool) := [(knownE1, knownU1), (knownE2, knownU2)]

end AntHighway
