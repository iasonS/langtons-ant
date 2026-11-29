import AntHighway.Encode

/-!
# Facts about a normal word (PROOF.md section 6), for the soundness of `encode`

* the range lemma: `walkX e m ∈ XR(m)`, `walkY u m ∈ YR(m)` for `m ≤ M`, so `wq e u r ∈ Reg(r)`;
* cells outside `Cells` are never visited (`wF = 0`);
* the colour rows: no visit of `z` in `[prevSlot z r, r)`, so the count up to `prevSlot z r`
  is the count up to `r`;
* the start picture: `wB z = 0` when `next z` does not exist, and
  `wB z = wF (next z) + wB (next z)` when it does.

Everything lives in the namespace `AntHighway.EncSound`.
-/

namespace AntHighway

namespace EncSound

open Enc

/-! ### Walks of unit steps -/

theorem walkX_succ (e : ℕ → Bool) (m : ℕ) :
    walkX e (m + 1) = walkX e m + if e m then 1 else -1 := rfl

theorem walkY_succ (u : ℕ → Bool) (m : ℕ) :
    walkY u (m + 1) = walkY u m + if u m then -1 else 1 := rfl

theorem walkX_step (e : ℕ → Bool) (m : ℕ) :
    walkX e (m + 1) = walkX e m + 1 ∨ walkX e (m + 1) = walkX e m - 1 := by
  rw [walkX_succ]
  cases e m <;> simp [sub_eq_add_neg]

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

/-! ### The shifts -/

theorem shifts_facts {P : ℕ} {s : Cell} (hs : s ∈ shifts P) :
    0 ≤ s.1 ∧ s.1 ≤ ((P / 2 : ℕ) : ℤ) ∧ s.2 < 0 ∧ -((P / 2 : ℕ) : ℤ) ≤ s.2 := by
  unfold shifts at hs
  simp at hs
  obtain ⟨sx, ⟨hsx, -⟩, a, ⟨ha, ha1, -⟩, rfl⟩ := hs
  simp only
  omega

/-! ### The range lemma (PROOF.md section 6) -/

section Word

variable {ρ : Rule} {P : ℕ} {s : Cell} {e u : ℕ → Bool}

/-- `X_m ∈ XR(m)` for `m ≤ M`. -/
theorem walkX_inXR (hw : IsNormalWord ρ P s e u) {m : ℕ} (hm : m ≤ P / 2) :
    inXR P s m (walkX e m) = true := by
  have h1 := unit_walk (w := walkX e) rfl (walkX_step e) m
  have h2 := unit_walk_diff (walkX_step e) m (P / 2 - m)
  rw [Nat.add_sub_cancel' hm, hw.N1x] at h2
  rw [inXR_iff]
  omega

/-- `Y_m ∈ YR(m)` for `m ≤ M`. -/
theorem walkY_inYR (hw : IsNormalWord ρ P s e u) {m : ℕ} (hm : m ≤ P / 2) :
    inYR P s m (walkY u m) = true := by
  have h1 := unit_walk (w := walkY u) rfl (walkY_step u) m
  have h2 := unit_walk_diff (walkY_step u) m (P / 2 - m)
  rw [Nat.add_sub_cancel' hm, hw.N1y] at h2
  have h3 : m = P / 2 ∨ s.2 < walkY u m := by
    rcases Nat.lt_or_ge m (P / 2) with h | h
    · exact Or.inr (hw.N2 m h)
    · exact Or.inl (by omega)
  rw [inYR_iff]
  omega

/-- `q(r) ∈ Reg(r)` for `r < P`. -/
theorem wq_inReg (hw : IsNormalWord ρ P s e u) (hP2 : P % 2 = 0) {r : ℕ} (hr : r < P) :
    inReg P s r (wq e u r) = true := by
  rw [inReg_iff]
  exact ⟨walkX_inXR hw (by omega), walkY_inYR hw (by omega)⟩

theorem wq_inCells (hw : IsNormalWord ρ P s e u) (hP2 : P % 2 = 0) {r : ℕ} (hr : r < P) :
    inCells P s (wq e u r) = true :=
  inCells_iff.mpr ⟨r, hr, wq_inReg hw hP2 hr⟩

/-- A cell outside `Cells` is not visited during the period. -/
theorem wF_eq_zero (hw : IsNormalWord ρ P s e u) (hP2 : P % 2 = 0) {z : Cell}
    (hz : inCells P s z = false) : wF e u P z = 0 := by
  unfold wF
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r hr hrz
  have := wq_inCells hw hP2 (Finset.mem_range.mp hr)
  rw [hrz, hz] at this
  exact Bool.false_ne_true this

/-! ### Colour rows: the count up to `prevSlot z r` is the count up to `r` -/

/-- No visit of `z` falls in `[prevSlot z r, r)`. -/
theorem filter_prevSlot (hw : IsNormalWord ρ P s e u) (hP2 : P % 2 = 0) (z : Cell) {r : ℕ}
    (hr : r ≤ P) :
    (Finset.range (prevSlot P s z r)).filter (fun r' => wq e u r' = z) =
      (Finset.range r).filter (fun r' => wq e u r' = z) := by
  ext r'
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_lt_of_le h1 (prevSlot_le z r), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    by_contra hcon
    have hgap := prevSlot_gap z r r' (Nat.le_of_not_lt hcon) h1
    have hreg := wq_inReg hw hP2 (r := r') (by omega)
    rw [h2, hgap] at hreg
    exact Bool.false_ne_true hreg

/-- The visits of `z` up to the end of the period are `wF z`. -/
theorem card_filter_lastSlot (hw : IsNormalWord ρ P s e u) (hP2 : P % 2 = 0) (z : Cell) :
    ((Finset.range (lastSlot P s z)).filter (fun r' => wq e u r' = z)).card = wF e u P z := by
  unfold lastSlot wF
  rw [filter_prevSlot hw hP2 z (le_refl P)]

/-- One more time step adds the visit at that time. -/
theorem card_filter_range_succ (q : ℕ → Cell) (z : Cell) (r : ℕ) :
    ((Finset.range (r + 1)).filter (fun r' => q r' = z)).card =
      ((Finset.range r).filter (fun r' => q r' = z)).card + if q r = z then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

/-! ### The start picture (PROOF.md section 6) -/

theorem sum_Icc_one_eq_sum_range (g : ℕ → ℕ) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, g i = ∑ i ∈ Finset.range N, g (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- Cells far along `s` are not in `Cells`: their `y` is at most `sy`. -/
theorem not_inCells_far (hP2 : P % 2 = 0) (hs : s ∈ shifts P) {z : Cell}
    (hz : z.2 ≤ ((P / 2 : ℕ) : ℤ)) {i : ℕ} (hi : P < i) :
    inCells P s (z + (i : ℤ) • s) = false := by
  have hsf := shifts_facts hs
  rcases hc : inCells P s (z + (i : ℤ) • s) with _ | _
  · rfl
  · exfalso
    obtain ⟨r, hr, hreg⟩ := inCells_iff.mp hc
    have habove := inReg_above hP2 hr hreg
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at habove
    have hmul : (i : ℤ) * s.2 ≤ -(i : ℤ) := by nlinarith
    omega

/-- No next cell: the start colour count is `0`. -/
theorem wB_of_nextJ_none (hw : IsNormalWord ρ P s e u) (hP2 : P % 2 = 0) {z : Cell}
    (hj : nextJ P s z = none) : wB e u P s z = 0 := by
  unfold wB
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_Icc] at hi
  exact wF_eq_zero hw hP2 (nextJ_none hj i hi.1 hi.2)

/-- With a next cell `w = z + j • s`: `B z = F w + B w`. -/
theorem wB_of_nextJ_some (hw : IsNormalWord ρ P s e u) (hP2 : P % 2 = 0) (hs : s ∈ shifts P)
    {z : Cell} (hz : inCells P s z = true) {j : ℕ} (hj : nextJ P s z = some j) :
    wB e u P s z = wF e u P (z + (j : ℤ) • s) + wB e u P s (z + (j : ℤ) • s) := by
  obtain ⟨hj1, hjP, -, hgap⟩ := nextJ_some hj
  have hzb : z.2 ≤ ((P / 2 : ℕ) : ℤ) := by
    obtain ⟨r, -, hr⟩ := inCells_iff.mp hz
    exact (inReg_box hr).2.2.2
  set g : ℕ → ℕ := fun i => wF e u P (z + ((i + 1 : ℕ) : ℤ) • s) with hg
  have hlow : ∀ i, i + 1 < j → g i = 0 := fun i hi =>
    wF_eq_zero hw hP2 (hgap (i + 1) (by omega) hi)
  have hhigh : ∀ i, P ≤ i → g i = 0 := fun i hi =>
    wF_eq_zero hw hP2 (not_inCells_far hP2 hs hzb (by omega))
  have e1 : wB e u P s z = ∑ i ∈ Finset.range P, g i := by
    unfold wB
    rw [sum_Icc_one_eq_sum_range]
  have e2 : wB e u P s (z + (j : ℤ) • s) = ∑ i ∈ Finset.range P, g (j + i) := by
    unfold wB
    rw [sum_Icc_one_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hg]
    congr 1
    ext <;> simp <;> ring
  rw [e1, e2]
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have e3 : ∑ i ∈ Finset.range P, g i = ∑ i ∈ Finset.range (j' + 1 + P), g i := by
    rw [add_comm (j' + 1) P, Finset.sum_range_add,
      Finset.sum_eq_zero (fun x _ => hhigh (P + x) (by omega)), add_zero]
  rw [e3, Finset.sum_range_add, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun x hx => hlow x (by rw [Finset.mem_range] at hx; omega)), zero_add]

end Word

end EncSound

end AntHighway
