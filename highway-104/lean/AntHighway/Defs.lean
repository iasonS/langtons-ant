import Mathlib

/-!
# Langton's ant: the definitions everything else rests on

Conventions (the same as `PROOF.md`):

* x grows to the right, y grows DOWN.
* Headings: `0` up `(0,-1)`, `1` right `(1,0)`, `2` down `(0,1)`, `3` left `(-1,0)`.
* A rule is one letter per colour. Letter R (`true`) turns clockwise on screen: heading `+ 1`.
  Letter L (`false`) turns the other way: heading `- 1`.

The real ant (`State`, `step`, `run`) is the object the main theorems talk about.
The abstract, two-sided highway (`IsHighway`) is the tool of the proof.

THIS FILE IS FROZEN. Proofs elsewhere may add lemmas, never change these definitions.
-/

namespace AntHighway

/-- A cell of the plane. -/
abbrev Cell := ℤ × ℤ

/-- The unit step of each heading (y grows down). -/
def dir : Fin 4 → Cell
  | 0 => (0, -1)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (-1, 0)

/-- A rule: one letter per colour, `true` = R, `false` = L. Colour `c` reads letter `c mod n`. -/
structure Rule where
  /-- The letters, one per colour: `true` = R, `false` = L. -/
  turns : List Bool
  ne : turns ≠ []

namespace Rule

/-- Number of colours. -/
def n (ρ : Rule) : ℕ := ρ.turns.length

/-- The letter read on colour `c` (colours are read modulo `n`). -/
def turnR (ρ : Rule) (c : ℕ) : Bool := ρ.turns.getD (c % ρ.n) false

end Rule

/-- The classic ant `RL`: colour 0 turns R, colour 1 turns L. -/
def RL : Rule := ⟨[true, false], by simp⟩

/-- The heading after reading letter `r` (true = R = clockwise on screen). -/
def turnHead (r : Bool) (h : Fin 4) : Fin 4 := if r then h + 1 else h - 1

/-! ## The real ant -/

/-- A real ant: the colour of every cell, where the ant stands, and where it faces.
Colours are natural numbers read modulo the rule's length; a visit adds one. -/
structure State where
  /-- The colour of every cell (read modulo the rule's length). -/
  grid : Cell → ℕ
  /-- The cell the ant stands on. -/
  pos : Cell
  /-- The way the ant faces: `0` up, `1` right, `2` down, `3` left. -/
  head : Fin 4

/-- One step: read the colour under the ant, turn by that letter, add one to the colour,
move one cell forward. -/
def step (ρ : Rule) (σ : State) : State :=
  { grid := Function.update σ.grid σ.pos (σ.grid σ.pos + 1)
    pos := σ.pos + dir (turnHead (ρ.turnR (σ.grid σ.pos)) σ.head)
    head := turnHead (ρ.turnR (σ.grid σ.pos)) σ.head }

/-- The state after `t` steps. -/
def run (ρ : Rule) (σ : State) : ℕ → State
  | 0 => σ
  | t + 1 => step ρ (run ρ σ t)

/-- The letter the ant reads at step `t` (`true`: it turns R). -/
def turnAt (ρ : Rule) (σ : State) (t : ℕ) : Bool :=
  ρ.turnR ((run ρ σ t).grid (run ρ σ t).pos)

/-- A finite picture: only finitely many cells have a colour other than 0. -/
def FinitePicture (σ : State) : Prop := {z : Cell | σ.grid z ≠ 0}.Finite

/-- From some step on, the ant repeats its motion every `P` steps, moved by `s ≠ 0`:
a highway of period `P` and shift `s`. -/
def EventuallyHighway (ρ : Rule) (σ : State) (P : ℕ) (s : Cell) : Prop :=
  0 < P ∧ s ≠ 0 ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    (run ρ σ (t + P)).pos = (run ρ σ t).pos + s ∧ (run ρ σ (t + P)).head = (run ρ σ t).head

/-! ## The abstract highway (PROOF.md section 0) -/

/-- The number of earlier visits to the cell of time `t` on a two-sided path. -/
noncomputable def visits (p : ℤ → Cell) (t : ℤ) : ℕ :=
  Set.ncard {t' : ℤ | t' < t ∧ p t' = p t}

/-- A highway of period `P` and shift `s` on blank background, (H1)-(H3) of PROOF.md:
`h t` is the heading when the ant stands on `p t`, before it turns. -/
structure IsHighway (ρ : Rule) (P : ℕ) (s : Cell) (p : ℤ → Cell) (h : ℤ → Fin 4) : Prop where
  P_pos : 0 < P
  s_ne : s ≠ 0
  per_pos : ∀ t : ℤ, p (t + P) = p t + s
  per_head : ∀ t : ℤ, h (t + P) = h t
  move : ∀ t : ℤ, p (t + 1) = p t + dir (h (t + 1))
  turn : ∀ t : ℤ, h (t + 1) = turnHead (ρ.turnR (visits p t)) (h t)

/-- The turn taken at time `t` by a two-sided path of headings (`true`: R). -/
def hTurn (h : ℤ → Fin 4) (t : ℤ) : Bool := decide (h (t + 1) = h t + 1)

end AntHighway
