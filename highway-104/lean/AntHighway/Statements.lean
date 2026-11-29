import AntHighway.Defs
import AntHighway.Known

/-!
# The results, stated with nothing but the definitions

This file imports only `Defs` (the ant) and `Known` (the classic word; it imports `Normal`), so
nothing proved elsewhere can change what these statements mean.

* `NoHighwayBelow104`, `Highway104IsClassic`, `ClassicExists`: `Main.lean` proves
  `main_theorem : (CertFacts → NoHighwayBelow104 ∧ Highway104IsClassic) ∧ ClassicExists`.
* `BlankEntersClassic`, about the ant on the blank grid `blank`: `Blank.lean` proves
  `rl_blank_classic : BlankEntersClassic`.

`classicWord` has 104 letters (`classicWord_length` in `Classic.lean`), so the default `false`
of `getD` is never read.

THIS FILE IS FROZEN.
-/

namespace AntHighway

/-- The classic ant, started on any finite picture (any cell, any heading), never settles
into a highway whose period is below 104. -/
def NoHighwayBelow104 : Prop :=
  ∀ σ : State, FinitePicture σ → ∀ (P : ℕ) (s : Cell), EventuallyHighway RL σ P s → 104 ≤ P

/-- If it settles into a highway of period 104, then from some step on it reads the classic
104-letter word, repeated, started at some place. -/
def Highway104IsClassic : Prop :=
  ∀ σ : State, FinitePicture σ → ∀ s : Cell, EventuallyHighway RL σ 104 s →
    ∃ t₁ j : ℕ, ∀ t : ℕ, t₁ ≤ t → turnAt RL σ t = classicWord.getD ((t + j) % 104) false

/-- The classic highway exists: some finite picture makes the ant read the classic word for
ever, moving by `(2,-2)` every 104 steps. -/
def ClassicExists : Prop :=
  ∃ σ : State, FinitePicture σ ∧ EventuallyHighway RL σ 104 (2, -2) ∧
    ∃ j : ℕ, ∀ t : ℕ, turnAt RL σ t = classicWord.getD ((t + j) % 104) false

/-- The blank grid: every colour 0, the ant at `(0,0)` heading up. -/
def blank : State := { grid := fun _ => 0, pos := (0, 0), head := 0 }

/-- The classic ant on the blank grid settles into a highway of period 104 and shift `(-2,2)`;
from step 9977 on it reads the classic word from its first letter; and it reads the classic
word, started at any place, from no earlier step on. -/
def BlankEntersClassic : Prop :=
  EventuallyHighway RL blank 104 (-2, 2) ∧
    (∀ t : ℕ, 9977 ≤ t → turnAt RL blank t = classicWord.getD ((t - 9977) % 104) false) ∧
    ∀ t₁ j : ℕ, (∀ t : ℕ, t₁ ≤ t → turnAt RL blank t = classicWord.getD ((t + j) % 104) false) →
      9977 ≤ t₁

end AntHighway
