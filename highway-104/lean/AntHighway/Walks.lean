import AntHighway.Normal

/-!
# The two walks of a normal word, at even and odd times

Facts about `walkX`, `walkY`, `wq` and `wtau` (`Normal.lean`) that both directions of Theorem A
(`NormalForm`, `Converse`) and the soundness of `encode` (`EncodeSound/Word`) use: the walks make
unit steps, and `wq` and `wtau` at the times `2m` and `2m + 1` of a period.
-/

namespace AntHighway

/-! ## Walks of unit steps -/

/-- One horizontal move: right (`+1`) iff `e m`. -/
theorem walkX_succ (e : ℕ → Bool) (m : ℕ) :
    walkX e (m + 1) = walkX e m + if e m then 1 else -1 := rfl

/-- One vertical move: up (`-1`, y grows down) iff `u m`. -/
theorem walkY_succ (u : ℕ → Bool) (m : ℕ) :
    walkY u (m + 1) = walkY u m + if u m then -1 else 1 := rfl

/-- The x walk makes unit steps. -/
theorem walkX_step (e : ℕ → Bool) (m : ℕ) :
    walkX e (m + 1) = walkX e m + 1 ∨ walkX e (m + 1) = walkX e m - 1 := by
  rw [walkX_succ]
  cases e m <;> simp [sub_eq_add_neg]

/-- The y walk makes unit steps. -/
theorem walkY_step (u : ℕ → Bool) (m : ℕ) :
    walkY u (m + 1) = walkY u m + 1 ∨ walkY u (m + 1) = walkY u m - 1 := by
  rw [walkY_succ]
  cases u m <;> simp [sub_eq_add_neg]

/-- A walk of unit steps from `0`: parity and size after `m` steps. -/
theorem unit_walk {w : ℕ → ℤ} (h0 : w 0 = 0)
    (hstep : ∀ m, w (m + 1) = w m + 1 ∨ w (m + 1) = w m - 1) (m : ℕ) :
    (w m + m) % 2 = 0 ∧ -(m : ℤ) ≤ w m ∧ w m ≤ m := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rcases hstep m with h | h <;> rw [h] <;> push_cast <;> omega

/-- A walk of unit steps moves at most `k` in `k` steps. -/
theorem unit_walk_diff {w : ℕ → ℤ}
    (hstep : ∀ m, w (m + 1) = w m + 1 ∨ w (m + 1) = w m - 1) (m k : ℕ) :
    w (m + k) - w m ≤ k ∧ w m - w (m + k) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    rcases hstep (m + k) with h | h <;> rw [h] <;> push_cast <;> omega

/-! ## The times `2m` and `2m + 1` of a period -/

/-- The vertical move into time `2m` went up: `u (m - 1)`, with `u (-1) := true`. -/
def upBit (u : ℕ → Bool) (m : ℕ) : Bool := if m = 0 then true else u (m - 1)

/-- At time `0` the ant came in going up. -/
theorem upBit_zero (u : ℕ → Bool) : upBit u 0 = true := by
  simp only [upBit, ↓reduceIte]

/-- The move into time `2m + 2` is move `2m + 1`: up iff `u m`. -/
theorem upBit_succ (u : ℕ → Bool) (m : ℕ) : upBit u (m + 1) = u m := by
  simp only [upBit, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    add_tsub_cancel_right]

/-- The cell at time `2m` is `(X m, Y m)`. -/
theorem wq_even (e u : ℕ → Bool) (m : ℕ) : wq e u (2 * m) = (walkX e m, walkY u m) := by
  have h3 : (2 * m) / 2 = m := by omega
  have h4 : (2 * m) % 2 = 0 := by omega
  simp only [wq, h3, h4, add_zero]

/-- The cell at time `2m + 1` is `(X (m + 1), Y m)`. -/
theorem wq_odd (e u : ℕ → Bool) (m : ℕ) :
    wq e u (2 * m + 1) = (walkX e (m + 1), walkY u m) := by
  have h3 : (2 * m + 1) / 2 = m := by omega
  have h4 : (2 * m + 1) % 2 = 1 := by omega
  simp only [wq, h3, h4]

/-- The turn at time `2m`: R iff `upBit u m = e m`. -/
theorem wtau_even (e u : ℕ → Bool) (m : ℕ) : wtau e u (2 * m) = (upBit u m == e m) := by
  have h3 : (2 * m) / 2 = m := by omega
  have h4 : (2 * m) % 2 = 0 := by omega
  simp only [wtau, h3, h4, ite_true, upBit]

/-- The turn at time `2m + 1`: R iff `e m ≠ u m`. -/
theorem wtau_odd (e u : ℕ → Bool) (m : ℕ) : wtau e u (2 * m + 1) = (e m != u m) := by
  have h3 : (2 * m + 1) / 2 = m := by omega
  have h4 : (2 * m + 1) % 2 = 1 := by omega
  simp only [wtau, h4, one_ne_zero, ↓reduceIte, h3]

end AntHighway
