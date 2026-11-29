import AntHighway.Defs
import AntHighway.Known

/-!
# The three results, stated with nothing but the definitions

This file imports only `Defs` (the ant) and `Known` (the classic word), so nothing proved
elsewhere can change what these statements mean. `Main.lean` proves them:
`main_theorem : (CertFacts → NoHighwayBelow104 ∧ Highway104IsClassic) ∧ ClassicExists`.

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

end AntHighway
