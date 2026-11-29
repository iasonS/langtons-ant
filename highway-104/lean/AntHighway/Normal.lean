import AntHighway.Defs

/-!
# Normal words (PROOF.md sections 3 and 5) and the list of cases

A normal word is the finite object the SAT problems talk about: two bit strings `e`, `u`
(index `m < M`, `M = P / 2`). Move `2m` goes right iff `e m`; move `2m+1` goes up iff `u m`.
The ant starts at `(0,0)` heading up, at a height record.

Bits are functions `ℕ → Bool`; only the values below `M` matter.

THIS FILE IS FROZEN. Proofs elsewhere may add lemmas, never change these definitions.
-/

namespace AntHighway

/-- `X m`: x after the first `m` horizontal moves. -/
def walkX (e : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | m + 1 => walkX e m + if e m then 1 else -1

/-- `Y m`: y after the first `m` vertical moves (up is `-1`, y grows down). -/
def walkY (u : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | m + 1 => walkY u m + if u m then -1 else 1

/-- The cell at time `r` of the period: `q (2m) = (X m, Y m)`, `q (2m+1) = (X (m+1), Y m)`. -/
def wq (e u : ℕ → Bool) (r : ℕ) : Cell := (walkX e (r / 2 + r % 2), walkY u (r / 2))

/-- The turn at time `r` of the period (`true`: R), with `u (-1) := true` (heading up at 0):
`tau (2m) = R ↔ (u (m-1) = e m)`, `tau (2m+1) = R ↔ (e m ≠ u m)`. -/
def wtau (e u : ℕ → Bool) (r : ℕ) : Bool :=
  if r % 2 = 0 then ((if r / 2 = 0 then true else u (r / 2 - 1)) == e (r / 2))
  else (e (r / 2) != u (r / 2))

/-- `F z`: visits to `z` during one period `[0, P)`. -/
def wF (e u : ℕ → Bool) (P : ℕ) (z : Cell) : ℕ :=
  ((Finset.range P).filter (fun r => wq e u r = z)).card

/-- `B z`: the start picture, i.e. the visits of all earlier periods,
`B z = Σ_{j ≥ 1} F (z + j s)`. Terms with `j > P` are zero for every cell a normal word visits
(their y is not above `s.2`), so the sum stops at `P`. -/
def wB (e u : ℕ → Bool) (P : ℕ) (s : Cell) (z : Cell) : ℕ :=
  ∑ j ∈ Finset.Icc 1 P, wF e u P (z + (j : ℤ) • s)

/-- The colour count the ant finds at time `r`: start picture plus the earlier visits of
this period. -/
def wcol (e u : ℕ → Bool) (P : ℕ) (s : Cell) (r : ℕ) : ℕ :=
  wB e u P s (wq e u r) + ((Finset.range r).filter (fun r' => wq e u r' = wq e u r)).card

/-- A normal word for `(ρ, P, s)`: (N1)-(N3) of PROOF.md section 5. -/
structure IsNormalWord (ρ : Rule) (P : ℕ) (s : Cell) (e u : ℕ → Bool) : Prop where
  N1x : walkX e (P / 2) = s.1
  N1y : walkY u (P / 2) = s.2
  N1u : u (P / 2 - 1) = true
  N2 : ∀ m, m < P / 2 → s.2 < walkY u m
  N3 : ∀ r, r < P → wtau e u r = ρ.turnR (wcol e u P s r)

/-- The shifts of the normal form for period `P` (PROOF.md section 3), in the order the
programs use: `sx` from `0` to `M`, then `a` from `1` to `M`, shift `(sx, -a)`, both of the
parity of `M`. -/
def shifts (P : ℕ) : List Cell :=
  ((List.range (P / 2 + 1)).filter (fun sx => (sx + P / 2) % 2 = 0)).flatMap (fun sx =>
    ((List.range (P / 2 + 1)).filter (fun a => 1 ≤ a ∧ (a + P / 2) % 2 = 0)).map
      (fun a => ((sx : ℤ), -(a : ℤ))))

/-- The even periods `2, 4, ..., 102`. -/
def periodsBelow104 : List ℕ := (List.range 51).map (fun i => 2 * (i + 1))

/-- Every case below period 104: 12,051 pairs (period, shift). -/
def casesBelow104 : List (ℕ × Cell) :=
  periodsBelow104.flatMap (fun P => (shifts P).map (fun s => (P, s)))

/-- The quadrant `Q` of PROOF.md section 3: `x ≥ 0`, `y < 0`. -/
def InQ (s : Cell) : Prop := 0 ≤ s.1 ∧ s.2 < 0

/-- Turning the plane by a quarter: `rot (x, y) = (-y, x)`; `rot (dir h) = dir (h + 1)`. -/
def rot (z : Cell) : Cell := (-z.2, z.1)

end AntHighway
