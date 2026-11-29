import AntHighway.Cnf

/-!
# The CNF of PROOF.md section 7

`encode ρ P s` is the CNF of PROOF.md section 7 for rule `ρ`, period `P`, shift `s`: the same
variables and the same clauses as `Enc(rule, P, s).build()` of `programs/core.py` with its default
options (`aux=False, fmax=0, obs=False, rec=(0,-1)`), up to the numbering of the variables and the
order of the clauses. This was tested on every case of `certCases` (see
`sat/tests/compare_core.py`). It is a total function; the soundness proof only needs even `P ≥ 2`
and `s ∈ shifts P`.

Contents: ranges and region; variables; clause families; the assignment a normal word induces;
then, after `encode`, lemmas for the soundness proof (numbering, region, slots, next cell, shape).

Notation: `M = P / 2`, `W = P + 1`, `n = ρ.n`, `s = (sx, sy)`. Literals are `plit v = v` and
`nlit v = -v`. All helper definitions live in the namespace `AntHighway.Enc`.

## Ranges and region (PROOF.md section 6)

* `inXR P s m a`:  `a ≡ m (mod 2)`, `-m ≤ a ≤ m`, `|a - sx| ≤ M - m` (written without `|·|`).
  This is `XR(m)`. It forces `m ≤ M` and `-M ≤ a ≤ M`.
* `inYR P s m b`:  `b ≡ m (mod 2)`, `-m ≤ b ≤ m`, `|b - sy| ≤ M - m`, and (`m = M` or `sy < b`).
  This is `YR(m)`.
* `coords P = [-M, ..., P - M]` (for even `P`: `-M .. M`), increasing. The rows of the walk are
  `(coords P).filter (inXR P s m)` and `(coords P).filter (inYR P s m)`, increasing like core.py.
* `inReg P s r z`: `inXR P s (r/2 + r%2) z.1 && inYR P s (r/2) z.2`, i.e. `z ∈ Reg(r)`
  (x after `r/2 + r%2` horizontal moves, y after `r/2` vertical moves, as in `wq`).
  Used only for `r < P`.
* `inCells P s z`: some `r < P` has `inReg P s r z` (`List.any` over `List.range P`).
  `cells P s`: the cells of `coords × coords` with `inCells`, each once.
* `visits P s`: the pairs `(r, (a, b))` with `r < P`, `a` in the x-row of time `r`, `b` in the
  y-row of time `r`, i.e. exactly the `(r, z)` with `r < P ∧ inReg P s r z`, each once.
* `prevSlot P s z r` (recursive): `1 + (the largest r' < r with inReg P s r' z)`, or `0` if there
  is none. `lastSlot P s z = prevSlot P s z P`.
  (Fact, not needed: the visitable times of a cell are `r₀, r₀ + 4, ...`, so `prevSlot` stops
  after 4 steps except at the first visit.)
* `nextJ P s z`: the smallest `j ∈ [1, P]` with `inCells P s (z + (j : ℤ) • s)` (`List.find?`).
  For `s ∈ shifts P` this is core.py's `next`: core.py searches `j = 1, 2, ...` while
  `b + j*sy > sy`; every cell has `y > sy`, and `b + j*sy ≤ sy` for `j ≥ P`.

## Variables

| variable    | number                                                         | meaning (true iff)  |
|-------------|----------------------------------------------------------------|---------------------|
| `e m`       | `varE P m = m + 1`                       (`m < M`)             | move `2m` goes right |
| `u m`       | `varU P m = M + m + 1`                   (`m < M`)             | move `2m+1` goes up  |
| `T r`       | `varT P r = P + r + 1`                   (`r < P`)             | turn `r` is R        |
| `X m a`     | `varX P m a = 2P+1 + m*W + (a+M).toNat`  (`m ≤ M`, `|a| ≤ M`)  | x after `m` horizontal moves is `a` |
| `Y m b`     | `varY P m b = 2P+1 + (M+1)*W + m*W + (b+M).toNat` (`m ≤ M`, `|b| ≤ M`) | y after `m` vertical moves is `b` |
| `G z slot k`| `varG P n z slot k = 2P+1 + 2*((M+1)*W) + (((z.1+M).toNat*W + (z.2+M).toNat)*W + slot)*n + k` (`|z.1|,|z.2| ≤ M`, `slot ≤ P`, `k < n`) | colour of `z` at `slot` is `k` |

Slots of the colour rows of a cell `z`: slot `0` = its colour at the start of the period
(`g^0` of PROOF.md); slot `r + 1` = its colour after time `r`, used only for the times `r` with
`inReg P s r z` (`g^i` for `r = r_i`). The last row (`g^last`) is slot `lastSlot P s z`.
The blocks `[1, M]`, `[M+1, 2M]`, `[P+1, 2P]`, X, Y, G are disjoint; numbers are positive; gaps
are allowed. At `P = 104`, `n = 2` the largest possible number is `2,326,588`.

## Clause families (in the order of `encode`)

1. `famC1 P` — (C1): `[u (M-1)]`.
2. `famC2 P` — (C2): for `m < M`, `turnEven P m` (`T 0 ↔ e 0`; for `m ≥ 1`
   `T (2m) ↔ (u (m-1) ↔ e m)`, 4 clauses) and `turnOdd P m` (`T (2m+1) ↔ (e m xor u m)`).
3. `famC3start P` — (C3) units `[X 0 0]`, `[Y 0 0]`.
4. `famWalkX P s = walkClauses P (inXR P s) (varX P) (varE P) 1` — (C3) for x: for `m < M`,
   `walkFwd`: for `a` in row `m`: `X m a ∧ e m → X (m+1) (a+1)` (or `¬(X m a ∧ e m)` if `a+1`
   is not in row `m+1`), `X m a ∧ ¬e m → X (m+1) (a-1)` (or the forbidding clause);
   `walkBwd`: for `a'` in row `m+1`: `X (m+1) a' ∧ e m → X m (a'-1)`, `X (m+1) a' ∧ ¬e m → X m (a'+1)`
   (or the forbidding clauses).
5. `famRowsX P s = rowClauses P (inXR P s) (varX P)` — row clauses for x: for `m ≤ M`,
   at least one `X m a` of the row, and `¬X m a ∨ ¬X m a'` for row members `a < a'`.
6. `famWalkY P s = walkClauses P (inYR P s) (varY P) (varU P) (-1)` — (C3) for y
   (`u m` true: y decreases by 1).
7. `famRowsY P s = rowClauses P (inYR P s) (varY P)` — row clauses for y.
8. `famC4start ρ P s` — (C4) for the rows `g^0`: `exactlyOne n (varG P n z 0)` for `z ∈ cells P s`.
9. `famC4visit ρ P s` — (C4) for the other rows: `exactlyOne n (varG P n z (r+1))` for
   `(r, z) ∈ visits P s`. (`exactlyOne n g`: `[g 0, ..., g (n-1)]` and `¬g i ∨ ¬g j`, `i < j`.)
10. `famC5 ρ P s` — (C5): for `(r, z) ∈ visits P s`,
   `visitClauses ρ x y t g0 g1` with `x = varX P (r/2 + r%2) z.1`, `y = varY P (r/2) z.2`,
   `t = varT P r`, `g0 = varG P n z (prevSlot P s z r)`, `g1 = varG P n z (r+1)`: for `k < n`
   `x ∧ y ∧ g0 k → g1 ((k+1) % n)`, `¬x ∧ g0 k → g1 k`, `¬y ∧ g0 k → g1 k`,
   `x ∧ y ∧ g0 k → (T r if ρ.turnR k else ¬T r)`.
11. `famC6 ρ P s` — (C6): for `z ∈ cells P s`, `startClauses n (varG P n z 0) f` where
   `f = none` if `nextJ P s z = none` (then `g0 0` and `¬g0 k` for `1 ≤ k < n`), and otherwise
   `f = some (varG P n w (lastSlot P s w))`, `w = z + (j : ℤ) • s` (then `g0 k ↔ f k`, `k < n`).

core.py also stops with an empty clause when `0 ∉ XR(0)` or `0 ∉ YR(0)`; that never happens for
`s ∈ shifts P`, and is not reproduced (for such `s` the row clauses of row 0 are then empty and
the CNF is unsatisfiable anyway).

## The assignment a normal word induces (for EncodeSound)

For a normal word `(e, u)` of `(ρ, P, s)`:
* `e m ↦ e m`, `u m ↦ u m`, `T r ↦ wtau e u r`;
* `X m a ↦ decide (a = walkX e m)`, `Y m b ↦ decide (b = walkY u m)`;
* `G z slot k ↦ decide (k = (wB e u P s z + ((Finset.range slot).filter (fun r' => wq e u r' = z)).card) % n)`;
* every other number: anything (say `false`).
`decode P n v` (below) recovers the meaning of a variable number; the lemmas `decode_varE`,
`decode_varU`, `decode_varT`, `decode_varX`, `decode_varY`, `decode_varG` say it inverts the
numbering on the ranges above. `wordAssign ρ P s e u = fun v => (decode P ρ.n v).eval ρ P s e u`
is exactly the assignment above, and `wordAssign_varE` ... `wordAssign_varG` give its value on
each variable (for arguments in the ranges of the table).
-/

namespace AntHighway

namespace Enc

/-! ### Literals -/

/-- The literal "variable `v` is true". -/
def plit (v : ℕ) : ℤ := (v : ℤ)

/-- The literal "variable `v` is false". -/
def nlit (v : ℕ) : ℤ := -(v : ℤ)

/-! ### Ranges, region, cells, slots (PROOF.md section 6) -/

/-- `a ∈ XR(m)`: x after `m` horizontal moves can be `a`. -/
def inXR (P : ℕ) (s : Cell) (m : ℕ) (a : ℤ) : Bool :=
  decide ((a + m) % 2 = 0 ∧ -(m : ℤ) ≤ a ∧ a ≤ m ∧
    a - s.1 ≤ ((P / 2 : ℕ) : ℤ) - m ∧ s.1 - a ≤ ((P / 2 : ℕ) : ℤ) - m)

/-- `b ∈ YR(m)`: y after `m` vertical moves can be `b` (and is above `sy` before the end). -/
def inYR (P : ℕ) (s : Cell) (m : ℕ) (b : ℤ) : Bool :=
  decide ((b + m) % 2 = 0 ∧ -(m : ℤ) ≤ b ∧ b ≤ m ∧
    b - s.2 ≤ ((P / 2 : ℕ) : ℤ) - m ∧ s.2 - b ≤ ((P / 2 : ℕ) : ℤ) - m ∧ (m = P / 2 ∨ s.2 < b))

/-- The candidate coordinates `-M, ..., P - M`, increasing. -/
def coords (P : ℕ) : List ℤ := (List.range (P + 1)).map (fun i : ℕ => (i : ℤ) - ((P / 2 : ℕ) : ℤ))

/-- `z ∈ Reg(r)`: the ant can be at `z` at time `r` of the period (for `r < P`). -/
def inReg (P : ℕ) (s : Cell) (r : ℕ) (z : Cell) : Bool :=
  inXR P s (r / 2 + r % 2) z.1 && inYR P s (r / 2) z.2

/-- `z ∈ Cells`: the ant can be at `z` at some time `r < P`. -/
def inCells (P : ℕ) (s : Cell) (z : Cell) : Bool := (List.range P).any (fun r => inReg P s r z)

/-- The list of `Cells`, each once. -/
def cells (P : ℕ) (s : Cell) : List Cell :=
  ((coords P).flatMap (fun a => (coords P).map (fun b => (a, b)))).filter (inCells P s)

/-- The pairs `(r, z)` with `r < P` and `z ∈ Reg(r)`, each once. -/
def visits (P : ℕ) (s : Cell) : List (ℕ × Cell) :=
  (List.range P).flatMap (fun r =>
    ((coords P).filter (inXR P s (r / 2 + r % 2))).flatMap (fun a =>
      ((coords P).filter (inYR P s (r / 2))).map (fun b => (r, (a, b)))))

/-- The slot of the colour row of `z` just before time `r`: `1 + (the largest r' < r with
`z ∈ Reg(r')`)`, or `0` (the start row) if there is none. -/
def prevSlot (P : ℕ) (s : Cell) (z : Cell) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if inReg P s r z then r + 1 else prevSlot P s z r

/-- The slot of the last colour row of `z` (its colour at the end of the period). -/
def lastSlot (P : ℕ) (s : Cell) (z : Cell) : ℕ := prevSlot P s z P

/-- `next(z) = z + j • s` for the smallest `j ∈ [1, P]` with `z + j • s ∈ Cells`. -/
def nextJ (P : ℕ) (s : Cell) (z : Cell) : Option ℕ :=
  (List.range' 1 P).find? (fun j => inCells P s (z + (j : ℤ) • s))

/-! ### Variable numbers (the bits use `varE`, `varU`, `varT` of `Cnf.lean`) -/

/-- `X m a`: x after `m` horizontal moves is `a`. -/
def varX (P m : ℕ) (a : ℤ) : ℕ :=
  2 * P + 1 + m * (P + 1) + (a + ((P / 2 : ℕ) : ℤ)).toNat

/-- `Y m b`: y after `m` vertical moves is `b`. -/
def varY (P m : ℕ) (b : ℤ) : ℕ :=
  2 * P + 1 + (P / 2 + 1) * (P + 1) + m * (P + 1) + (b + ((P / 2 : ℕ) : ℤ)).toNat

/-- `G z slot k`: the colour of cell `z` at `slot` is `k` (`n` colours). -/
def varG (P n : ℕ) (z : Cell) (slot k : ℕ) : ℕ :=
  2 * P + 1 + 2 * ((P / 2 + 1) * (P + 1)) +
    ((((z.1 + ((P / 2 : ℕ) : ℤ)).toNat * (P + 1) + (z.2 + ((P / 2 : ℕ) : ℤ)).toNat) * (P + 1)
      + slot) * n + k)

/-! ### Clause families -/

/-- (C1) the heading at time `P` is up: `u (M-1)`. -/
def famC1 (P : ℕ) : CNF := [[plit (varU P (P / 2 - 1))]]

/-- (C2) the turn at the even time `2m`: `T 0 ↔ e 0`; `T (2m) ↔ (u (m-1) ↔ e m)` for `m ≥ 1`. -/
def turnEven (P m : ℕ) : CNF :=
  if m = 0 then
    [[nlit (varT P 0), plit (varE P 0)], [plit (varT P 0), nlit (varE P 0)]]
  else
    [[nlit (varU P (m - 1)), nlit (varE P m), plit (varT P (2 * m))],
     [plit (varU P (m - 1)), plit (varE P m), plit (varT P (2 * m))],
     [nlit (varU P (m - 1)), plit (varE P m), nlit (varT P (2 * m))],
     [plit (varU P (m - 1)), nlit (varE P m), nlit (varT P (2 * m))]]

/-- (C2) the turn at the odd time `2m+1`: `T (2m+1) ↔ (e m xor u m)`. -/
def turnOdd (P m : ℕ) : CNF :=
  [[nlit (varE P m), nlit (varU P m), nlit (varT P (2 * m + 1))],
   [plit (varE P m), plit (varU P m), nlit (varT P (2 * m + 1))],
   [nlit (varE P m), plit (varU P m), plit (varT P (2 * m + 1))],
   [plit (varE P m), nlit (varU P m), plit (varT P (2 * m + 1))]]

/-- (C2) all turn bits. -/
def famC2 (P : ℕ) : CNF := (List.range (P / 2)).flatMap (fun m => turnEven P m ++ turnOdd P m)

/-- (C3) the walk starts at `(0, 0)`. -/
def famC3start (P : ℕ) : CNF := [[plit (varX P 0 0)], [plit (varY P 0 0)]]

/-- (C3) forward clauses of one coordinate at step `m` (core.py `walk`): `R` is the range,
`W` the one-hot variables, `bit m` the move bit, `d` the change when the bit is true. -/
def walkFwd (P : ℕ) (R : ℕ → ℤ → Bool) (W : ℕ → ℤ → ℕ) (bit : ℕ → ℕ) (d : ℤ) (m : ℕ) : CNF :=
  ((coords P).filter (R m)).flatMap (fun a =>
    [if R (m + 1) (a + d) then [nlit (W m a), nlit (bit m), plit (W (m + 1) (a + d))]
      else [nlit (W m a), nlit (bit m)],
     if R (m + 1) (a - d) then [nlit (W m a), plit (bit m), plit (W (m + 1) (a - d))]
      else [nlit (W m a), plit (bit m)]])

/-- (C3) backward clauses of one coordinate at step `m`. -/
def walkBwd (P : ℕ) (R : ℕ → ℤ → Bool) (W : ℕ → ℤ → ℕ) (bit : ℕ → ℕ) (d : ℤ) (m : ℕ) : CNF :=
  ((coords P).filter (R (m + 1))).flatMap (fun a =>
    [if R m (a - d) then [nlit (W (m + 1) a), nlit (bit m), plit (W m (a - d))]
      else [nlit (W (m + 1) a), nlit (bit m)],
     if R m (a + d) then [nlit (W (m + 1) a), plit (bit m), plit (W m (a + d))]
      else [nlit (W (m + 1) a), plit (bit m)]])

/-- (C3) all walk clauses of one coordinate. -/
def walkClauses (P : ℕ) (R : ℕ → ℤ → Bool) (W : ℕ → ℤ → ℕ) (bit : ℕ → ℕ) (d : ℤ) : CNF :=
  (List.range (P / 2)).flatMap (fun m => walkFwd P R W bit d m ++ walkBwd P R W bit d m)

/-- Row clauses of one coordinate: for `m ≤ M`, at least one of the row, at most one
(`¬W m a ∨ ¬W m a'` for row members `a < a'`). -/
def rowClauses (P : ℕ) (R : ℕ → ℤ → Bool) (W : ℕ → ℤ → ℕ) : CNF :=
  (List.range (P / 2 + 1)).flatMap (fun m =>
    ((coords P).filter (R m)).map (fun a => plit (W m a)) ::
      ((coords P).filter (R m)).flatMap (fun a =>
        ((coords P).filter (fun a' => R m a' && decide (a < a'))).map
          (fun a' => [nlit (W m a), nlit (W m a')])))

/-- (C3) x walk: bit `e`, `+1` when it is true. -/
def famWalkX (P : ℕ) (s : Cell) : CNF := walkClauses P (inXR P s) (varX P) (varE P) 1

/-- Row clauses of x. -/
def famRowsX (P : ℕ) (s : Cell) : CNF := rowClauses P (inXR P s) (varX P)

/-- (C3) y walk: bit `u`, `-1` (up) when it is true. -/
def famWalkY (P : ℕ) (s : Cell) : CNF := walkClauses P (inYR P s) (varY P) (varU P) (-1)

/-- Row clauses of y. -/
def famRowsY (P : ℕ) (s : Cell) : CNF := rowClauses P (inYR P s) (varY P)

/-- Exactly one of `g 0, ..., g (n-1)`. -/
def exactlyOne (n : ℕ) (g : ℕ → ℕ) : CNF :=
  (List.range n).map (fun k => plit (g k)) ::
    (List.range n).flatMap (fun i =>
      ((List.range n).filter (fun j => decide (i < j))).map (fun j => [nlit (g i), nlit (g j)]))

/-- (C4) the start rows `g^0(z)`, `z ∈ Cells`. -/
def famC4start (ρ : Rule) (P : ℕ) (s : Cell) : CNF :=
  (cells P s).flatMap (fun z => exactlyOne ρ.n (varG P ρ.n z 0))

/-- (C4) the rows after each visitable time. -/
def famC4visit (ρ : Rule) (P : ℕ) (s : Cell) : CNF :=
  (visits P s).flatMap (fun v => exactlyOne ρ.n (varG P ρ.n v.2 (v.1 + 1)))

/-- (C5) one visitable time: `x`, `y` say "the ant is here", `t` is the turn of that time,
`g0` the row before, `g1` the row after. -/
def visitClauses (ρ : Rule) (x y t : ℕ) (g0 g1 : ℕ → ℕ) : CNF :=
  (List.range ρ.n).flatMap (fun k =>
    [[nlit x, nlit y, nlit (g0 k), plit (g1 ((k + 1) % ρ.n))],
     [plit x, nlit (g0 k), plit (g1 k)],
     [plit y, nlit (g0 k), plit (g1 k)],
     [nlit x, nlit y, nlit (g0 k), if ρ.turnR k then plit t else nlit t]])

/-- (C5) every visitable time of every cell. -/
def famC5 (ρ : Rule) (P : ℕ) (s : Cell) : CNF :=
  (visits P s).flatMap (fun v =>
    visitClauses ρ (varX P (v.1 / 2 + v.1 % 2) v.2.1) (varY P (v.1 / 2) v.2.2) (varT P v.1)
      (varG P ρ.n v.2 (prevSlot P s v.2 v.1)) (varG P ρ.n v.2 (v.1 + 1)))

/-- (C6) one start row `g0`: equal to the row `f` (last row of the next cell), or colour `0`
when there is no next cell. -/
def startClauses (n : ℕ) (g0 : ℕ → ℕ) : Option (ℕ → ℕ) → CNF
  | none => [plit (g0 0)] :: (List.range' 1 (n - 1)).map (fun k => [nlit (g0 k)])
  | some f => (List.range n).flatMap (fun k => [[nlit (g0 k), plit (f k)], [plit (g0 k), nlit (f k)]])

/-- (C6) the start picture: `g^0(z) = g^last(next(z))`, or colour `0`. -/
def famC6 (ρ : Rule) (P : ℕ) (s : Cell) : CNF :=
  (cells P s).flatMap (fun z =>
    startClauses ρ.n (varG P ρ.n z 0)
      ((nextJ P s z).map (fun j : ℕ =>
        varG P ρ.n (z + (j : ℤ) • s) (lastSlot P s (z + (j : ℤ) • s)))))

end Enc

open Enc in
/-- The CNF of PROOF.md section 7 for `(ρ, P, s)`. -/
def encode (ρ : Rule) (P : ℕ) (s : Cell) : CNF :=
  famC1 P ++ famC2 P ++ famC3start P ++ famWalkX P s ++ famRowsX P s ++ famWalkY P s ++
    famRowsY P s ++ famC4start ρ P s ++ famC4visit ρ P s ++ famC5 ρ P s ++ famC6 ρ P s

/-! ## Lemmas for the soundness proof (EncodeSound.lean)

Numbering: `decode` and `decode_varE` ... `decode_varG`; the induced assignment `wordAssign` and
`wordAssign_varE` ... `wordAssign_varG`; positivity `var*_pos`; literals `litTrue_plit`,
`litTrue_nlit`. Region: `mem_coords`, `inXR_iff`, `inYR_iff`, `inXR_bound`,
`inYR_bound`, `mem_row`, `mem_xrow`, `mem_yrow`, `inReg_iff`, `inReg_box`, `inReg_above`,
`inCells_iff`, `mem_cells`, `mem_visits`. Slots: `prevSlot_le`, `prevSlot_gap`, `prevSlot_succ`,
`lastSlot_le`, `lastSlot_gap`. Next cell: `nextJ_some`, `nextJ_none`. Shape: `encode_eq`,
`mem_encode` and one membership lemma per family (`mem_famC2`, `mem_walkClauses`, `mem_walkFwd`,
`mem_walkBwd`, `mem_rowClauses`, `mem_exactlyOne`, `mem_famC4start`, `mem_famC4visit`,
`mem_visitClauses`, `mem_famC5`, `mem_startClauses_none`, `mem_startClauses_some`, `mem_famC6`).
-/

namespace Enc

/-! ### Literals -/

theorem litTrue_plit (asg : ℕ → Bool) {v : ℕ} (hv : 0 < v) : litTrue asg (plit v) = asg v := by
  simp [litTrue, plit, hv]

theorem litTrue_nlit (asg : ℕ → Bool) (v : ℕ) : litTrue asg (nlit v) = !asg v := by
  simp [litTrue, nlit]

/-! ### Decoding variable numbers -/

/-- What a variable number stands for. -/
inductive Meaning where
  | e (m : ℕ)
  | u (m : ℕ)
  | T (r : ℕ)
  | X (m : ℕ) (a : ℤ)
  | Y (m : ℕ) (b : ℤ)
  | G (z : Cell) (slot k : ℕ)
  | other
  deriving DecidableEq, Repr

/-- Decode an offset `w` into the G block. -/
def decodeG (P n w : ℕ) : Meaning :=
  if 0 < n ∧ w / n / (P + 1) < (P + 1) * (P + 1) then
    .G ((((w / n / (P + 1)) / (P + 1) : ℕ) : ℤ) - ((P / 2 : ℕ) : ℤ),
        (((w / n / (P + 1)) % (P + 1) : ℕ) : ℤ) - ((P / 2 : ℕ) : ℤ)) (w / n % (P + 1)) (w % n)
  else .other

/-- Decode an offset `w` into the Y block (and beyond). -/
def decodeY (P n w : ℕ) : Meaning :=
  if w < (P / 2 + 1) * (P + 1) then .Y (w / (P + 1)) (((w % (P + 1) : ℕ) : ℤ) - ((P / 2 : ℕ) : ℤ))
  else decodeG P n (w - (P / 2 + 1) * (P + 1))

/-- Decode an offset `w` into the X block (and beyond). -/
def decodeX (P n w : ℕ) : Meaning :=
  if w < (P / 2 + 1) * (P + 1) then .X (w / (P + 1)) (((w % (P + 1) : ℕ) : ℤ) - ((P / 2 : ℕ) : ℤ))
  else decodeY P n (w - (P / 2 + 1) * (P + 1))

/-- The meaning of variable number `v` for period `P` and `n` colours. -/
def decode (P n v : ℕ) : Meaning :=
  if v = 0 then .other
  else if v ≤ P / 2 then .e (v - 1)
  else if v ≤ 2 * (P / 2) then .u (v - P / 2 - 1)
  else if v ≤ P then .other
  else if v ≤ 2 * P then .T (v - P - 1)
  else decodeX P n (v - (2 * P + 1))

theorem decode_varE {P n m : ℕ} (hm : m < P / 2) : decode P n (varE P m) = .e m := by
  unfold decode varE
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

theorem decode_varU {P n m : ℕ} (hm : m < P / 2) : decode P n (varU P m) = .u m := by
  unfold decode varU
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

theorem decode_varT {P n r : ℕ} (hr : r < P) : decode P n (varT P r) = .T r := by
  unfold decode varT
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 1
  omega

/-- Two-level mixed radix: `(j + m * W) / W = m`, `(j + m * W) % W = j` for `j < W`. -/
theorem radix_div {W j m : ℕ} (hj : j < W) : (j + m * W) / W = m := by
  rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]

theorem radix_mod {W j m : ℕ} (hj : j < W) : (j + m * W) % W = j := by
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

/-- A row index below `M + 1` stays below the size `(M + 1) * W` of its block. -/
theorem radix_lt {W j m M : ℕ} (hj : j < W) (hm : m ≤ M) : j + m * W < (M + 1) * W := by
  have h1 : m * W ≤ M * W := Nat.mul_le_mul_right W hm
  have h2 : (M + 1) * W = M * W + W := Nat.succ_mul M W
  omega

theorem toNat_off {a : ℤ} {M : ℕ} (h : -(M : ℤ) ≤ a) : (((a + M).toNat : ℕ) : ℤ) - M = a := by
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem decode_varX {P n m : ℕ} {a : ℤ} (hm : m ≤ P / 2) (ha : -((P / 2 : ℕ) : ℤ) ≤ a)
    (ha' : a ≤ ((P / 2 : ℕ) : ℤ)) : decode P n (varX P m a) = .X m a := by
  have hj : (a + ((P / 2 : ℕ) : ℤ)).toNat < P + 1 := by omega
  have hlt := radix_lt (W := P + 1) hj hm
  unfold decode varX
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hw : 2 * P + 1 + m * (P + 1) + (a + ((P / 2 : ℕ) : ℤ)).toNat - (2 * P + 1)
      = (a + ((P / 2 : ℕ) : ℤ)).toNat + m * (P + 1) := by omega
  rw [hw]
  unfold decodeX
  rw [ite_eq_left hlt, radix_div hj, radix_mod hj, toNat_off ha]

theorem decode_varY {P n m : ℕ} {b : ℤ} (hm : m ≤ P / 2) (hb : -((P / 2 : ℕ) : ℤ) ≤ b)
    (hb' : b ≤ ((P / 2 : ℕ) : ℤ)) : decode P n (varY P m b) = .Y m b := by
  have hj : (b + ((P / 2 : ℕ) : ℤ)).toNat < P + 1 := by omega
  have hlt := radix_lt (W := P + 1) hj hm
  unfold decode varY
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hw : 2 * P + 1 + (P / 2 + 1) * (P + 1) + m * (P + 1) + (b + ((P / 2 : ℕ) : ℤ)).toNat
      - (2 * P + 1) = (P / 2 + 1) * (P + 1) + ((b + ((P / 2 : ℕ) : ℤ)).toNat + m * (P + 1)) := by
    omega
  rw [hw]
  unfold decodeX
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  unfold decodeY
  rw [ite_eq_left hlt, radix_div hj, radix_mod hj, toNat_off hb]

theorem decode_varG {P n : ℕ} {z : Cell} {slot k : ℕ}
    (h1 : -((P / 2 : ℕ) : ℤ) ≤ z.1) (h1' : z.1 ≤ ((P / 2 : ℕ) : ℤ))
    (h2 : -((P / 2 : ℕ) : ℤ) ≤ z.2) (h2' : z.2 ≤ ((P / 2 : ℕ) : ℤ))
    (hslot : slot ≤ P) (hk : k < n) : decode P n (varG P n z slot k) = .G z slot k := by
  obtain ⟨x, y⟩ := z
  simp only at h1 h1' h2 h2'
  have hjx : (x + ((P / 2 : ℕ) : ℤ)).toNat < P + 1 := by omega
  have hjy : (y + ((P / 2 : ℕ) : ℤ)).toNat < P + 1 := by omega
  have hs : slot < P + 1 := by omega
  have ex := toNat_off h1
  have ey := toNat_off h2
  unfold decode varG
  generalize (x + ((P / 2 : ℕ) : ℤ)).toNat = jx at hjx ex ⊢
  generalize (y + ((P / 2 : ℕ) : ℤ)).toNat = jy at hjy ey ⊢
  have hc_lt : jy + jx * (P + 1) < (P + 1) * (P + 1) := radix_lt hjy (Nat.le_of_lt_succ hjx)
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hw : 2 * P + 1 + 2 * ((P / 2 + 1) * (P + 1)) + (((jx * (P + 1) + jy) * (P + 1) + slot) * n + k)
      - (2 * P + 1) = (P / 2 + 1) * (P + 1) +
        ((P / 2 + 1) * (P + 1) + (k + (slot + (jy + jx * (P + 1)) * (P + 1)) * n)) := by
    have : ((jx * (P + 1) + jy) * (P + 1) + slot) * n + k
        = k + (slot + (jy + jx * (P + 1)) * (P + 1)) * n := by ring
    omega
  rw [hw]
  unfold decodeX
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  unfold decodeY
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  unfold decodeG
  rw [radix_div hk, radix_mod hk, radix_div hs, radix_mod hs, ite_eq_left ⟨by omega, hc_lt⟩,
    radix_div hjy, radix_mod hjy, ex, ey]


/-! ### The assignment a word induces -/

/-- The value of a meaning under the assignment that the word `(e, u)` induces
(header: "The assignment a normal word induces"). -/
def Meaning.eval (ρ : Rule) (P : ℕ) (s : Cell) (e u : ℕ → Bool) : Meaning → Bool
  | .e m => e m
  | .u m => u m
  | .T r => wtau e u r
  | .X m a => decide (a = walkX e m)
  | .Y m b => decide (b = walkY u m)
  | .G z slot k =>
    decide (k = (wB e u P s z + ((Finset.range slot).filter (fun r' => wq e u r' = z)).card) % ρ.n)
  | .other => false

/-- The assignment of all variables that the word `(e, u)` induces. -/
def wordAssign (ρ : Rule) (P : ℕ) (s : Cell) (e u : ℕ → Bool) (v : ℕ) : Bool :=
  (decode P ρ.n v).eval ρ P s e u

theorem wordAssign_varE {ρ : Rule} {P : ℕ} {s : Cell} {e u : ℕ → Bool} {m : ℕ} (hm : m < P / 2) :
    wordAssign ρ P s e u (varE P m) = e m := by
  simp [wordAssign, decode_varE hm, Meaning.eval]

theorem wordAssign_varU {ρ : Rule} {P : ℕ} {s : Cell} {e u : ℕ → Bool} {m : ℕ} (hm : m < P / 2) :
    wordAssign ρ P s e u (varU P m) = u m := by
  simp [wordAssign, decode_varU hm, Meaning.eval]

theorem wordAssign_varT {ρ : Rule} {P : ℕ} {s : Cell} {e u : ℕ → Bool} {r : ℕ} (hr : r < P) :
    wordAssign ρ P s e u (varT P r) = wtau e u r := by
  simp [wordAssign, decode_varT hr, Meaning.eval]

theorem wordAssign_varX {ρ : Rule} {P : ℕ} {s : Cell} {e u : ℕ → Bool} {m : ℕ} {a : ℤ}
    (hm : m ≤ P / 2) (ha : -((P / 2 : ℕ) : ℤ) ≤ a) (ha' : a ≤ ((P / 2 : ℕ) : ℤ)) :
    wordAssign ρ P s e u (varX P m a) = decide (a = walkX e m) := by
  simp [wordAssign, decode_varX hm ha ha', Meaning.eval]

theorem wordAssign_varY {ρ : Rule} {P : ℕ} {s : Cell} {e u : ℕ → Bool} {m : ℕ} {b : ℤ}
    (hm : m ≤ P / 2) (hb : -((P / 2 : ℕ) : ℤ) ≤ b) (hb' : b ≤ ((P / 2 : ℕ) : ℤ)) :
    wordAssign ρ P s e u (varY P m b) = decide (b = walkY u m) := by
  simp [wordAssign, decode_varY hm hb hb', Meaning.eval]

theorem wordAssign_varG {ρ : Rule} {P : ℕ} {s : Cell} {e u : ℕ → Bool} {z : Cell} {slot k : ℕ}
    (h1 : -((P / 2 : ℕ) : ℤ) ≤ z.1) (h1' : z.1 ≤ ((P / 2 : ℕ) : ℤ))
    (h2 : -((P / 2 : ℕ) : ℤ) ≤ z.2) (h2' : z.2 ≤ ((P / 2 : ℕ) : ℤ))
    (hslot : slot ≤ P) (hk : k < ρ.n) :
    wordAssign ρ P s e u (varG P ρ.n z slot k) =
      decide (k = (wB e u P s z + ((Finset.range slot).filter (fun r' => wq e u r' = z)).card) % ρ.n) := by
  simp only [wordAssign, decode_varG h1 h1' h2 h2' hslot hk, Meaning.eval]

/-! ### Variable numbers are positive -/

theorem varE_pos (P m : ℕ) : 0 < varE P m := by unfold varE; omega
theorem varU_pos (P m : ℕ) : 0 < varU P m := by unfold varU; omega
theorem varT_pos (P r : ℕ) : 0 < varT P r := by unfold varT; omega
theorem varX_pos (P m : ℕ) (a : ℤ) : 0 < varX P m a := by unfold varX; omega
theorem varY_pos (P m : ℕ) (b : ℤ) : 0 < varY P m b := by unfold varY; omega
theorem varG_pos (P n : ℕ) (z : Cell) (slot k : ℕ) : 0 < varG P n z slot k := by unfold varG; omega

/-! ### Ranges, rows, region -/

theorem mem_coords {P : ℕ} {a : ℤ} :
    a ∈ coords P ↔ -((P / 2 : ℕ) : ℤ) ≤ a ∧ a ≤ (P : ℤ) - ((P / 2 : ℕ) : ℤ) := by
  unfold coords
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨(a + ((P / 2 : ℕ) : ℤ)).toNat, by omega, by omega⟩

theorem inXR_iff {P : ℕ} {s : Cell} {m : ℕ} {a : ℤ} :
    inXR P s m a = true ↔ ((a + m) % 2 = 0 ∧ -(m : ℤ) ≤ a ∧ a ≤ m ∧
      a - s.1 ≤ ((P / 2 : ℕ) : ℤ) - m ∧ s.1 - a ≤ ((P / 2 : ℕ) : ℤ) - m) := by
  simp [inXR]

theorem inYR_iff {P : ℕ} {s : Cell} {m : ℕ} {b : ℤ} :
    inYR P s m b = true ↔ ((b + m) % 2 = 0 ∧ -(m : ℤ) ≤ b ∧ b ≤ m ∧
      b - s.2 ≤ ((P / 2 : ℕ) : ℤ) - m ∧ s.2 - b ≤ ((P / 2 : ℕ) : ℤ) - m ∧ (m = P / 2 ∨ s.2 < b)) := by
  simp [inYR]

theorem inXR_bound {P : ℕ} {s : Cell} {m : ℕ} {a : ℤ} (h : inXR P s m a = true) :
    m ≤ P / 2 ∧ -(m : ℤ) ≤ a ∧ a ≤ m := by
  rw [inXR_iff] at h
  omega

theorem inYR_bound {P : ℕ} {s : Cell} {m : ℕ} {b : ℤ} (h : inYR P s m b = true) :
    m ≤ P / 2 ∧ -(m : ℤ) ≤ b ∧ b ≤ m := by
  rw [inYR_iff] at h
  omega

/-- The rows of the walk: members of `coords` with `R m`, for any `R` that implies `|a| ≤ M`. -/
theorem mem_row {P : ℕ} {R : ℕ → ℤ → Bool}
    (hR : ∀ m a, R m a = true → -((P / 2 : ℕ) : ℤ) ≤ a ∧ a ≤ ((P / 2 : ℕ) : ℤ)) {m : ℕ} {a : ℤ} :
    a ∈ (coords P).filter (R m) ↔ R m a = true := by
  rw [List.mem_filter, mem_coords]
  constructor
  · exact fun h => h.2
  · intro h
    have := hR m a h
    exact ⟨by omega, h⟩

theorem inXR_box {P : ℕ} {s : Cell} : ∀ m a, inXR P s m a = true →
    -((P / 2 : ℕ) : ℤ) ≤ a ∧ a ≤ ((P / 2 : ℕ) : ℤ) := by
  intro m a h
  have := inXR_bound h
  omega

theorem inYR_box {P : ℕ} {s : Cell} : ∀ m b, inYR P s m b = true →
    -((P / 2 : ℕ) : ℤ) ≤ b ∧ b ≤ ((P / 2 : ℕ) : ℤ) := by
  intro m b h
  have := inYR_bound h
  omega

theorem mem_xrow {P : ℕ} {s : Cell} {m : ℕ} {a : ℤ} :
    a ∈ (coords P).filter (inXR P s m) ↔ inXR P s m a = true := mem_row inXR_box

theorem mem_yrow {P : ℕ} {s : Cell} {m : ℕ} {b : ℤ} :
    b ∈ (coords P).filter (inYR P s m) ↔ inYR P s m b = true := mem_row inYR_box

theorem inReg_iff {P : ℕ} {s : Cell} {r : ℕ} {z : Cell} :
    inReg P s r z = true ↔ inXR P s (r / 2 + r % 2) z.1 = true ∧ inYR P s (r / 2) z.2 = true := by
  simp [inReg]

/-- Every cell of a region lies in the box `[-M, M]²`. -/
theorem inReg_box {P : ℕ} {s : Cell} {r : ℕ} {z : Cell} (h : inReg P s r z = true) :
    -((P / 2 : ℕ) : ℤ) ≤ z.1 ∧ z.1 ≤ ((P / 2 : ℕ) : ℤ) ∧
      -((P / 2 : ℕ) : ℤ) ≤ z.2 ∧ z.2 ≤ ((P / 2 : ℕ) : ℤ) := by
  rw [inReg_iff] at h
  have h1 := inXR_box _ _ h.1
  have h2 := inYR_box _ _ h.2
  omega

/-- For even `P`, every cell of a region `r < P` lies strictly above `sy`. -/
theorem inReg_above {P : ℕ} {s : Cell} {r : ℕ} {z : Cell} (hP : P % 2 = 0) (hr : r < P)
    (h : inReg P s r z = true) : s.2 < z.2 := by
  rw [inReg_iff, inYR_iff] at h
  omega

theorem inCells_iff {P : ℕ} {s : Cell} {z : Cell} :
    inCells P s z = true ↔ ∃ r, r < P ∧ inReg P s r z = true := by
  simp [inCells]

theorem mem_cells {P : ℕ} {s : Cell} {z : Cell} : z ∈ cells P s ↔ inCells P s z = true := by
  unfold cells
  rw [List.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨r, -, hr⟩ := inCells_iff.mp h
    have hb := inReg_box hr
    simp only [List.mem_flatMap, List.mem_map, mem_coords]
    exact ⟨z.1, by omega, z.2, by omega, rfl⟩

theorem mem_visits {P : ℕ} {s : Cell} {v : ℕ × Cell} :
    v ∈ visits P s ↔ v.1 < P ∧ inReg P s v.1 v.2 = true := by
  obtain ⟨r, a, b⟩ := v
  unfold visits
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, mem_xrow, mem_yrow, inReg_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr', a', ha', b', hb', rfl, rfl, rfl⟩
    exact ⟨hr', ha', hb'⟩
  · rintro ⟨hr, ha, hb⟩
    exact ⟨r, hr, a, ha, b, hb, rfl, rfl, rfl⟩

/-! ### Slots -/

theorem prevSlot_le {P : ℕ} {s : Cell} (z : Cell) : ∀ r, prevSlot P s z r ≤ r
  | 0 => le_refl 0
  | r + 1 => by
    unfold prevSlot
    split
    · exact le_refl _
    · exact Nat.le_succ_of_le (prevSlot_le z r)

/-- No visitable time of `z` lies in `[prevSlot z r, r)`. -/
theorem prevSlot_gap {P : ℕ} {s : Cell} (z : Cell) :
    ∀ r r', prevSlot P s z r ≤ r' → r' < r → inReg P s r' z = false
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | r + 1, r', h1, h2 => by
    unfold prevSlot at h1
    split at h1
    · omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
      · exact prevSlot_gap z r r' h1 h
      · subst h
        simpa using ‹¬inReg P s r' z = true›

/-- A positive slot comes from a visitable time: `prevSlot z r = r' + 1` with `z ∈ Reg(r')`, `r' < r`. -/
theorem prevSlot_succ {P : ℕ} {s : Cell} (z : Cell) :
    ∀ r r', prevSlot P s z r = r' + 1 → r' < r ∧ inReg P s r' z = true
  | 0, _, h => by simp [prevSlot] at h
  | r + 1, r', h => by
    unfold prevSlot at h
    split at h
    · obtain rfl : r = r' := by omega
      exact ⟨Nat.lt_succ_self _, ‹_›⟩
    · have := prevSlot_succ z r r' h
      exact ⟨Nat.lt_succ_of_lt this.1, this.2⟩

theorem lastSlot_le {P : ℕ} {s : Cell} (z : Cell) : lastSlot P s z ≤ P := prevSlot_le z P

/-- No visitable time of `z` lies in `[lastSlot z, P)`. -/
theorem lastSlot_gap {P : ℕ} {s : Cell} (z : Cell) {r' : ℕ} (h1 : lastSlot P s z ≤ r')
    (h2 : r' < P) : inReg P s r' z = false := prevSlot_gap z P r' h1 h2

/-! ### The next cell along `s` -/

theorem find?_range'_some {p : ℕ → Bool} :
    ∀ {a n j : ℕ}, (List.range' a n).find? p = some j →
      a ≤ j ∧ j < a + n ∧ p j = true ∧ ∀ i, a ≤ i → i < j → p i = false
  | _, 0, _, h => by simp at h
  | a, n + 1, j, h => by
    rw [List.range'_succ, List.find?_cons] at h
    split at h
    · rename_i hpa
      obtain rfl := Option.some.inj h
      exact ⟨le_refl _, by omega, hpa, fun i h1 h2 => absurd h2 (by omega)⟩
    · rename_i hpa
      obtain ⟨h1, h2, h3, h4⟩ := find?_range'_some h
      refine ⟨by omega, by omega, h3, fun i hi hij => ?_⟩
      rcases Nat.lt_or_ge i (a + 1) with h | h
      · obtain rfl : i = a := by omega
        exact hpa
      · exact h4 i h hij

theorem find?_range'_none {p : ℕ → Bool} {a n : ℕ} (h : (List.range' a n).find? p = none) :
    ∀ i, a ≤ i → i < a + n → p i = false := by
  intro i h1 h2
  rw [List.find?_eq_none] at h
  simpa using h i (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem nextJ_some {P : ℕ} {s z : Cell} {j : ℕ} (h : nextJ P s z = some j) :
    1 ≤ j ∧ j ≤ P ∧ inCells P s (z + (j : ℤ) • s) = true ∧
      ∀ i, 1 ≤ i → i < j → inCells P s (z + (i : ℤ) • s) = false := by
  obtain ⟨h1, h2, h3, h4⟩ := find?_range'_some h
  exact ⟨h1, by omega, h3, h4⟩

theorem nextJ_none {P : ℕ} {s z : Cell} (h : nextJ P s z = none) :
    ∀ i, 1 ≤ i → i ≤ P → inCells P s (z + (i : ℤ) • s) = false := by
  intro i h1 h2
  exact find?_range'_none h i h1 (by omega)

/-! ### Shape of the CNF -/

theorem encode_eq (ρ : Rule) (P : ℕ) (s : Cell) :
    encode ρ P s = famC1 P ++ famC2 P ++ famC3start P ++ famWalkX P s ++ famRowsX P s ++
      famWalkY P s ++ famRowsY P s ++ famC4start ρ P s ++ famC4visit ρ P s ++ famC5 ρ P s ++
      famC6 ρ P s := rfl

theorem mem_encode {ρ : Rule} {P : ℕ} {s : Cell} {C : Clause} :
    C ∈ encode ρ P s ↔ C ∈ famC1 P ∨ C ∈ famC2 P ∨ C ∈ famC3start P ∨ C ∈ famWalkX P s ∨
      C ∈ famRowsX P s ∨ C ∈ famWalkY P s ∨ C ∈ famRowsY P s ∨ C ∈ famC4start ρ P s ∨
      C ∈ famC4visit ρ P s ∨ C ∈ famC5 ρ P s ∨ C ∈ famC6 ρ P s := by
  simp only [encode_eq, List.mem_append, or_assoc]

theorem mem_famC2 {P : ℕ} {C : Clause} :
    C ∈ famC2 P ↔ ∃ m, m < P / 2 ∧ (C ∈ turnEven P m ∨ C ∈ turnOdd P m) := by
  simp [famC2]

theorem mem_walkClauses {P : ℕ} {R : ℕ → ℤ → Bool} {W : ℕ → ℤ → ℕ} {bit : ℕ → ℕ} {d : ℤ}
    {C : Clause} : C ∈ walkClauses P R W bit d ↔
      ∃ m, m < P / 2 ∧ (C ∈ walkFwd P R W bit d m ∨ C ∈ walkBwd P R W bit d m) := by
  simp [walkClauses]

theorem mem_walkFwd {P : ℕ} {R : ℕ → ℤ → Bool} {W : ℕ → ℤ → ℕ} {bit : ℕ → ℕ} {d : ℤ} {m : ℕ}
    {C : Clause} : C ∈ walkFwd P R W bit d m ↔ ∃ a, a ∈ (coords P).filter (R m) ∧
      (C = (if R (m + 1) (a + d) = true then [nlit (W m a), nlit (bit m), plit (W (m + 1) (a + d))]
          else [nlit (W m a), nlit (bit m)]) ∨
       C = (if R (m + 1) (a - d) = true then [nlit (W m a), plit (bit m), plit (W (m + 1) (a - d))]
          else [nlit (W m a), plit (bit m)])) := by
  simp only [walkFwd, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

theorem mem_walkBwd {P : ℕ} {R : ℕ → ℤ → Bool} {W : ℕ → ℤ → ℕ} {bit : ℕ → ℕ} {d : ℤ} {m : ℕ}
    {C : Clause} : C ∈ walkBwd P R W bit d m ↔ ∃ a, a ∈ (coords P).filter (R (m + 1)) ∧
      (C = (if R m (a - d) = true then [nlit (W (m + 1) a), nlit (bit m), plit (W m (a - d))]
          else [nlit (W (m + 1) a), nlit (bit m)]) ∨
       C = (if R m (a + d) = true then [nlit (W (m + 1) a), plit (bit m), plit (W m (a + d))]
          else [nlit (W (m + 1) a), plit (bit m)])) := by
  simp only [walkBwd, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

theorem mem_rowClauses {P : ℕ} {R : ℕ → ℤ → Bool} {W : ℕ → ℤ → ℕ} {C : Clause} :
    C ∈ rowClauses P R W ↔ ∃ m, m ≤ P / 2 ∧
      (C = ((coords P).filter (R m)).map (fun a => plit (W m a)) ∨
       ∃ a a', a ∈ (coords P).filter (R m) ∧ R m a' = true ∧ a < a' ∧ a' ∈ coords P ∧
         C = [nlit (W m a), nlit (W m a')]) := by
  simp only [rowClauses, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Nat.lt_succ_iff]
  constructor
  · rintro ⟨m, hm, h | ⟨a, ha, a', ⟨ha'1, ha'2, ha'3⟩, rfl⟩⟩
    · exact ⟨m, hm, Or.inl h⟩
    · exact ⟨m, hm, Or.inr ⟨a, a', ha, ha'2, ha'3, ha'1, rfl⟩⟩
  · rintro ⟨m, hm, h | ⟨a, a', ha, h2, h3, h1, rfl⟩⟩
    · exact ⟨m, hm, Or.inl h⟩
    · exact ⟨m, hm, Or.inr ⟨a, ha, a', ⟨h1, h2, h3⟩, rfl⟩⟩

theorem mem_exactlyOne {n : ℕ} {g : ℕ → ℕ} {C : Clause} :
    C ∈ exactlyOne n g ↔ C = (List.range n).map (fun k => plit (g k)) ∨
      ∃ i j, i < j ∧ j < n ∧ C = [nlit (g i), nlit (g j)] := by
  simp only [exactlyOne, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, j, hij, hj, rfl⟩
  · rintro (h | ⟨i, j, hij, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, by omega, j, ⟨hj, hij⟩, rfl⟩

theorem mem_famC4start {ρ : Rule} {P : ℕ} {s : Cell} {C : Clause} :
    C ∈ famC4start ρ P s ↔ ∃ z, inCells P s z = true ∧ C ∈ exactlyOne ρ.n (varG P ρ.n z 0) := by
  simp only [famC4start, List.mem_flatMap, mem_cells]

theorem mem_famC4visit {ρ : Rule} {P : ℕ} {s : Cell} {C : Clause} :
    C ∈ famC4visit ρ P s ↔ ∃ v : ℕ × Cell, (v.1 < P ∧ inReg P s v.1 v.2 = true) ∧
      C ∈ exactlyOne ρ.n (varG P ρ.n v.2 (v.1 + 1)) := by
  simp only [famC4visit, List.mem_flatMap, mem_visits]

theorem mem_visitClauses {ρ : Rule} {x y t : ℕ} {g0 g1 : ℕ → ℕ} {C : Clause} :
    C ∈ visitClauses ρ x y t g0 g1 ↔ ∃ k, k < ρ.n ∧
      (C = [nlit x, nlit y, nlit (g0 k), plit (g1 ((k + 1) % ρ.n))] ∨
       C = [plit x, nlit (g0 k), plit (g1 k)] ∨
       C = [plit y, nlit (g0 k), plit (g1 k)] ∨
       C = [nlit x, nlit y, nlit (g0 k), if ρ.turnR k = true then plit t else nlit t]) := by
  simp only [visitClauses, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false]

theorem mem_famC5 {ρ : Rule} {P : ℕ} {s : Cell} {C : Clause} :
    C ∈ famC5 ρ P s ↔ ∃ v : ℕ × Cell, (v.1 < P ∧ inReg P s v.1 v.2 = true) ∧
      C ∈ visitClauses ρ (varX P (v.1 / 2 + v.1 % 2) v.2.1) (varY P (v.1 / 2) v.2.2) (varT P v.1)
        (varG P ρ.n v.2 (prevSlot P s v.2 v.1)) (varG P ρ.n v.2 (v.1 + 1)) := by
  simp only [famC5, List.mem_flatMap, mem_visits]

theorem mem_startClauses_none {n : ℕ} {g0 : ℕ → ℕ} {C : Clause} :
    C ∈ startClauses n g0 none ↔ C = [plit (g0 0)] ∨ ∃ k, 1 ≤ k ∧ k < n ∧ C = [nlit (g0 k)] := by
  simp only [startClauses, List.mem_cons, List.mem_map, List.mem_range'_1]
  constructor
  · rintro (h | ⟨k, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, h1, by omega, rfl⟩
  · rintro (h | ⟨k, h1, h2, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, ⟨h1, by omega⟩, rfl⟩

theorem mem_startClauses_some {n : ℕ} {g0 f : ℕ → ℕ} {C : Clause} :
    C ∈ startClauses n g0 (some f) ↔ ∃ k, k < n ∧
      (C = [nlit (g0 k), plit (f k)] ∨ C = [plit (g0 k), nlit (f k)]) := by
  simp only [startClauses, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false]

theorem mem_famC6 {ρ : Rule} {P : ℕ} {s : Cell} {C : Clause} :
    C ∈ famC6 ρ P s ↔ ∃ z, inCells P s z = true ∧
      C ∈ startClauses ρ.n (varG P ρ.n z 0)
        ((nextJ P s z).map (fun j : ℕ => varG P ρ.n (z + (j : ℤ) • s) (lastSlot P s (z + (j : ℤ) • s)))) := by
  simp only [famC6, List.mem_flatMap, mem_cells]

end Enc

end AntHighway
