import AntHighway.Basic

/-!
# Theorem A, from normal words to highways (PROOF.md section 5, "<=")

The construction (helpers in the namespace `AntHighway.Converse`):

* the path `pathOf (wq e u) P s`: time `r + k P` (`r < P`) is at `wq e u r + k • s`;
* the headings `headOf e u P`: time `r + k P` faces `headAt e u r`, the heading of the move into
  `wq e u r`: for `r = 2m` up iff `m = 0` or `u (m - 1)` (`upBit`), for `r = 2m+1` right iff `e m`.

(N1) closes the period: `wq e u P = wq e u 0 + s` and `headAt e u P = headAt e u 0` (up).
The visit count is the colour count of (N3) (`visits_pathOf`): the earlier visits of the cell of
time `r + k P` are `r' + k P` with `r' < r` and `wq e u r' = wq e u r`, and `r' + (k - j) P`,
`j ≥ 1`, with `wq e u r' = wq e u r + j • s`; there are none with `j > P` because every cell of
the period has `y` in `(s.2, P/2)` and `s.2 < 0` (`wq_far`, from (N2)).
The hypothesis `s ∈ shifts P` is not needed.
-/

namespace AntHighway

namespace Converse

/-! ## The construction -/

/-- The two-sided path of a period: `pathOf q P s (r + k P) = q r + k • s` for `r < P`. -/
def pathOf (q : ℕ → Cell) (P : ℕ) (s : Cell) (t : ℤ) : Cell :=
  q (t % (P : ℤ)).toNat + (t / (P : ℤ)) • s

/-- The vertical move into time `2m` went up: `u (m - 1)`, with `u (-1) := true`. -/
def upBit (u : ℕ → Bool) (m : ℕ) : Bool := if m = 0 then true else u (m - 1)

/-- The heading at time `r` of the period: the heading of the move into `wq e u r`. -/
def headAt (e u : ℕ → Bool) (r : ℕ) : Fin 4 :=
  if r % 2 = 0 then (if upBit u (r / 2) then 0 else 2) else (if e (r / 2) then 1 else 3)

/-- The two-sided heading path. -/
def headOf (e u : ℕ → Bool) (P : ℕ) (t : ℤ) : Fin 4 := headAt e u (t % (P : ℤ)).toNat

/-! ## Arithmetic of `r + k P` -/

theorem emod_toNat_eval {P r : ℕ} (hr : r < P) (k : ℤ) :
    (((r : ℤ) + k * P) % (P : ℤ)).toNat = r := by
  rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.toNat_natCast r

theorem ediv_eval {P r : ℕ} (hr : r < P) (k : ℤ) :
    ((r : ℤ) + k * P) / (P : ℤ) = k := by
  rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  exact zero_add k

/-- Every time is `r + k P` with `r < P`. -/
theorem decomp {P : ℕ} (hP : 0 < P) (t : ℤ) :
    ∃ (r : ℕ) (k : ℤ), r < P ∧ t = (r : ℤ) + k * P := by
  have h1 := Int.emod_lt_of_pos t (show (0 : ℤ) < P by omega)
  have h2 := Int.emod_nonneg t (show (P : ℤ) ≠ 0 by omega)
  have h3 := Int.emod_add_mul_ediv t P
  refine ⟨(t % (P : ℤ)).toNat, t / P, ?_, ?_⟩
  · omega
  · rw [Int.toNat_of_nonneg h2]
    linarith [mul_comm (t / (P : ℤ)) (P : ℤ)]

theorem pathOf_eval (q : ℕ → Cell) {P r : ℕ} (s : Cell) (hr : r < P) (k : ℤ) :
    pathOf q P s ((r : ℤ) + k * P) = q r + k • s := by
  unfold pathOf
  rw [emod_toNat_eval hr, ediv_eval hr]

theorem headOf_eval (e u : ℕ → Bool) {P r : ℕ} (hr : r < P) (k : ℤ) :
    headOf e u P ((r : ℤ) + k * P) = headAt e u r := by
  unfold headOf
  rw [emod_toNat_eval hr]

/-! ## The walk -/

theorem walkY_le (u : ℕ → Bool) (m : ℕ) : walkY u m ≤ m := by
  induction m with
  | zero => simp only [walkY, Nat.cast_zero, le_refl]
  | succ m ih =>
    simp only [walkY]
    split <;> push_cast <;> omega

theorem upBit_zero (u : ℕ → Bool) : upBit u 0 = true := by
  simp only [upBit, ↓reduceIte]

theorem upBit_succ (u : ℕ → Bool) (m : ℕ) : upBit u (m + 1) = u m := by
  simp only [upBit, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    add_tsub_cancel_right]

theorem headAt_even (e u : ℕ → Bool) (m : ℕ) :
    headAt e u (2 * m) = if upBit u m then 0 else 2 := by
  have h3 : (2 * m) / 2 = m := by omega
  have h4 : (2 * m) % 2 = 0 := by omega
  simp only [headAt, h3, h4, ite_true]

theorem headAt_odd (e u : ℕ → Bool) (m : ℕ) :
    headAt e u (2 * m + 1) = if e m then 1 else 3 := by
  have h3 : (2 * m + 1) / 2 = m := by omega
  have h4 : (2 * m + 1) % 2 = 1 := by omega
  simp only [headAt, h4, one_ne_zero, ↓reduceIte, h3, Fin.isValue]

theorem wtau_even (e u : ℕ → Bool) (m : ℕ) : wtau e u (2 * m) = (upBit u m == e m) := by
  have h3 : (2 * m) / 2 = m := by omega
  have h4 : (2 * m) % 2 = 0 := by omega
  simp only [wtau, h3, h4, ite_true, upBit]

theorem wtau_odd (e u : ℕ → Bool) (m : ℕ) : wtau e u (2 * m + 1) = (e m != u m) := by
  have h3 : (2 * m + 1) / 2 = m := by omega
  have h4 : (2 * m + 1) % 2 = 1 := by omega
  simp only [wtau, h4, one_ne_zero, ↓reduceIte, h3]

theorem wq_even (e u : ℕ → Bool) (m : ℕ) : wq e u (2 * m) = (walkX e m, walkY u m) := by
  have h3 : (2 * m) / 2 = m := by omega
  have h4 : (2 * m) % 2 = 0 := by omega
  simp only [wq, h3, h4, add_zero]

theorem wq_odd (e u : ℕ → Bool) (m : ℕ) :
    wq e u (2 * m + 1) = (walkX e (m + 1), walkY u m) := by
  have h3 : (2 * m + 1) / 2 = m := by omega
  have h4 : (2 * m + 1) % 2 = 1 := by omega
  simp only [wq, h3, h4]

/-- The moves of the walk are unit steps in the heading of `headAt`. -/
theorem wq_succ (e u : ℕ → Bool) (r : ℕ) :
    wq e u (r + 1) = wq e u r + dir (headAt e u (r + 1)) := by
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · rw [wq_odd, wq_even, headAt_odd]
    cases h : e m
    · simp only [walkX, h, Bool.false_eq_true, ↓reduceIte, Int.reduceNeg, dir, Fin.isValue,
        Prod.mk_add_mk, add_zero]
    · simp only [walkX, h, ↓reduceIte, dir, Fin.isValue, Prod.mk_add_mk, add_zero]
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, wq_even, wq_odd, headAt_even, upBit_succ]
    cases h : u m
    · simp only [walkY, h, Bool.false_eq_true, ↓reduceIte, dir, Fin.isValue, Prod.mk_add_mk,
        add_zero]
    · simp only [walkY, h, ↓reduceIte, Int.reduceNeg, dir, Fin.isValue, Prod.mk_add_mk, add_zero]

/-- The headings of `headAt` turn by the turns `wtau` of the word. -/
theorem headAt_succ (e u : ℕ → Bool) (r : ℕ) :
    headAt e u (r + 1) = turnHead (wtau e u r) (headAt e u r) := by
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · rw [headAt_odd, headAt_even, wtau_even]
    cases upBit u m <;> cases e m <;> decide
  · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, headAt_even, headAt_odd, wtau_odd, upBit_succ]
    cases e m <;> cases u m <;> decide

/-! ## Counting the visits of a periodic path -/

section counting

variable (q : ℕ → Cell) (P : ℕ) (s : Cell)

/-- The visits to `z` in one block of times `[K P, K P + n)`, `n ≤ P`. -/
theorem card_block {n : ℕ} (hn : n ≤ P) (K : ℤ) (z : Cell) :
    ((Finset.Ico (K * P) (K * P + n)).filter (fun t' => pathOf q P s t' = z)).card =
      ((Finset.range n).filter (fun r' => q r' + K • s = z)).card := by
  apply Finset.card_nbij' (fun t' => (t' - K * P).toNat) (fun r' => (r' : ℤ) + K * P)
  · intro t' ht'
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq, Finset.mem_range] at ht' ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := ht'
    refine ⟨by omega, ?_⟩
    have h4 : (((t' - K * P).toNat : ℕ) : ℤ) + K * P = t' := by omega
    rw [← pathOf_eval q s (show (t' - K * P).toNat < P by omega) K, h4]
    exact h3
  · intro r' hr'
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq, Finset.mem_range] at hr' ⊢
    obtain ⟨h1, h2⟩ := hr'
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [pathOf_eval q s (by omega) K]
    exact h2
  · intro t' ht'
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at ht'
    simp only
    omega
  · intro r' _
    simp only [add_sub_cancel_right, Int.toNat_natCast]

/-- `J` whole blocks before time `k P`. -/
theorem card_blocks (k : ℤ) (z : Cell) (J : ℕ) :
    ((Finset.Ico ((k - J) * P) (k * P)).filter (fun t' => pathOf q P s t' = z)).card =
      ∑ j ∈ Finset.Icc 1 J, ((Finset.range P).filter (fun r' => q r' + (k - j) • s = z)).card := by
  induction J with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, Nat.cast_zero, sub_zero,
      Finset.Ico_self, Finset.filter_empty, Finset.card_empty]
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    have hPnn : (0 : ℤ) ≤ P := Nat.cast_nonneg P
    have hJnn : (0 : ℤ) ≤ (J : ℤ) * P := mul_nonneg (Nat.cast_nonneg J) hPnn
    have h1 : (k - ((J + 1 : ℕ) : ℤ)) * P ≤ (k - J) * P := by push_cast; nlinarith
    have h2 : (k - (J : ℤ)) * P ≤ k * P := by nlinarith
    have hb : ((Finset.Ico ((k - ((J + 1 : ℕ) : ℤ)) * P) ((k - J) * P)).filter
        (fun t' => pathOf q P s t' = z)).card =
        ((Finset.range P).filter (fun r' => q r' + (k - ((J + 1 : ℕ) : ℤ)) • s = z)).card := by
      have h3 : (k - (J : ℤ)) * P = (k - ((J + 1 : ℕ) : ℤ)) * P + ((P : ℕ) : ℤ) := by
        push_cast; ring
      rw [h3]
      exact card_block q P s le_rfl _ _
    rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)), hb, add_comm]

theorem smul_shift_iff (a b : Cell) (k j : ℤ) :
    a + (k - j) • s = b + k • s ↔ a = b + j • s := by
  rw [sub_smul]
  constructor
  · intro h
    calc a = a + (k • s - j • s) - (k • s - j • s) := by abel
      _ = b + k • s - (k • s - j • s) := by rw [h]
      _ = b + j • s := by abel
  · intro h
    rw [h]
    abel

/-- The visit count of a periodic path: the visits of earlier periods (at most `P` periods back,
by `hfar`) plus the earlier visits of this period. -/
theorem visits_pathOf (hP : 0 < P)
    (hfar : ∀ r r' : ℕ, r < P → r' < P → ∀ j : ℕ, P < j → q r' ≠ q r + (j : ℤ) • s)
    {r : ℕ} (hr : r < P) (k : ℤ) :
    visits (pathOf q P s) ((r : ℤ) + k * P) =
      ∑ j ∈ Finset.Icc 1 P, ((Finset.range P).filter (fun r' => q r' = q r + (j : ℤ) • s)).card +
      ((Finset.range r).filter (fun r' => q r' = q r)).card := by
  have hpt : pathOf q P s ((r : ℤ) + k * P) = q r + k • s := pathOf_eval q s hr k
  have hPnn : (0 : ℤ) ≤ P := Nat.cast_nonneg P
  have hset :
      {t' : ℤ | t' < (r : ℤ) + k * P ∧ pathOf q P s t' = pathOf q P s ((r : ℤ) + k * P)} =
      ↑((Finset.Ico ((k - (P : ℕ)) * P) ((r : ℤ) + k * P)).filter
        (fun t' => pathOf q P s t' = pathOf q P s ((r : ℤ) + k * P))) := by
    ext t'
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨hlt, heq⟩
      refine ⟨⟨?_, hlt⟩, heq⟩
      obtain ⟨r', k', hr', rfl⟩ := decomp hP t'
      rw [pathOf_eval q s hr', hpt] at heq
      by_contra hcon
      have hk' : k' < k - P := by
        by_contra h'
        rw [not_lt] at h'
        apply hcon
        have : (k - P) * P ≤ k' * P := mul_le_mul_of_nonneg_right h' hPnn
        linarith [(Nat.cast_nonneg r' : (0 : ℤ) ≤ r')]
      apply hfar r r' hr hr' (k - k').toNat (by omega)
      rw [show (((k - k').toNat : ℕ) : ℤ) = k - k' by omega]
      have := (smul_shift_iff s (q r') (q r) k (k - k')).1
      rw [show k - (k - k') = k' by ring] at this
      exact this heq
    · rintro ⟨⟨_, hlt⟩, heq⟩
      exact ⟨hlt, heq⟩
  unfold visits
  rw [hset, Set.ncard_coe_finset]
  have h1 : (k - (P : ℕ)) * (P : ℤ) ≤ k * P := by nlinarith
  have h2 : k * (P : ℤ) ≤ (r : ℤ) + k * P := by linarith [(Nat.cast_nonneg r : (0 : ℤ) ≤ r)]
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)), card_blocks,
    show (r : ℤ) + k * P = k * P + (r : ℕ) by ring, card_block q P s hr.le]
  rw [show k * (P : ℤ) + (r : ℕ) = (r : ℤ) + k * P by ring, hpt]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.filter_congr
    intro r' _
    exact smul_shift_iff s _ _ _ _
  · congr 1
    apply Finset.filter_congr
    intro r' _
    exact add_left_inj _

end counting

/-! ## The highway of a normal word -/

section normal

variable {ρ : Rule} {P : ℕ} {s : Cell} {e u : ℕ → Bool}

theorem two_mul_half (hPe : Even P) : 2 * (P / 2) = P := by
  obtain ⟨M, rfl⟩ := hPe
  omega

/-- No cell of the period is visited again more than `P` periods later: all cells of the period
have `y > s.2` (N2), `y < P / 2`, and `s.2 < 0`. -/
theorem wq_far (hP : 0 < P) (hPe : Even P) (hw : IsNormalWord ρ P s e u) {r r' : ℕ}
    (hr : r < P) (hr' : r' < P) {j : ℕ} (hj : P < j) : wq e u r' ≠ wq e u r + (j : ℤ) • s := by
  intro heq
  have hM := two_mul_half hPe
  have hy : walkY u (r' / 2) = walkY u (r / 2) + (j : ℤ) * s.2 := by
    have := congrArg Prod.snd heq
    simp only [wq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
    exact this
  have hN2 := hw.N2 (r' / 2) (by omega)
  have hs2 : s.2 < 0 := by
    have := hw.N2 0 (by omega)
    simpa only [walkY] using this
  have hle := walkY_le u (r / 2)
  have hrM : ((r / 2 : ℕ) : ℤ) < P := by omega
  have hjP : (P : ℤ) < j := by exact_mod_cast hj
  have key : ((j : ℤ) - 1) * (s.2 + 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith

/-- The cell at time `P` is the cell at time `0` moved by the shift (N1). -/
theorem wq_P (hPe : Even P) (hw : IsNormalWord ρ P s e u) : wq e u P = wq e u 0 + s := by
  have hM := two_mul_half hPe
  rw [← hM, wq_even, show 0 = 2 * 0 by rfl, wq_even, hw.N1x, hw.N1y]
  simp only [walkX, walkY, Prod.mk_zero_zero, zero_add, Prod.mk.eta]

/-- The heading at time `P` is up, the heading at time `0` (N1: the last move went up). -/
theorem headAt_P (hP : 0 < P) (hPe : Even P) (hw : IsNormalWord ρ P s e u) :
    headAt e u P = headAt e u 0 := by
  have hM := two_mul_half hPe
  have hu := hw.N1u
  rw [← hM, headAt_even, show 0 = 2 * 0 by rfl, headAt_even, upBit_zero]
  obtain ⟨M', hM'⟩ : ∃ M', P / 2 = M' + 1 := ⟨P / 2 - 1, by omega⟩
  rw [hM', upBit_succ]
  rw [hM'] at hu
  simp only [Nat.add_sub_cancel] at hu
  simp only [hu, ↓reduceIte]

/-- One step from `r + k P`, including the step from `P - 1` to `P = 0 + (k + 1) P`. -/
theorem pathOf_succ (hP : 0 < P) (hPe : Even P) (hw : IsNormalWord ρ P s e u) {r : ℕ}
    (hr : r < P) (k : ℤ) :
    pathOf (wq e u) P s ((r : ℤ) + k * P + 1) = wq e u (r + 1) + k • s := by
  rcases Nat.lt_or_ge (r + 1) P with h | h
  · rw [show (r : ℤ) + k * P + 1 = ((r + 1 : ℕ) : ℤ) + k * P by push_cast; ring,
      pathOf_eval _ s h]
  · have hr1 : r + 1 = P := by omega
    rw [show (r : ℤ) + k * P + 1 = ((0 : ℕ) : ℤ) + (k + 1) * P by
        push_cast; rw [← hr1]; push_cast; ring,
      pathOf_eval _ s hP, hr1, wq_P hPe hw, add_smul, one_smul]
    abel

theorem headOf_succ (hP : 0 < P) (hPe : Even P) (hw : IsNormalWord ρ P s e u) {r : ℕ}
    (hr : r < P) (k : ℤ) :
    headOf e u P ((r : ℤ) + k * P + 1) = headAt e u (r + 1) := by
  rcases Nat.lt_or_ge (r + 1) P with h | h
  · rw [show (r : ℤ) + k * P + 1 = ((r + 1 : ℕ) : ℤ) + k * P by push_cast; ring,
      headOf_eval _ _ h]
  · have hr1 : r + 1 = P := by omega
    rw [show (r : ℤ) + k * P + 1 = ((0 : ℕ) : ℤ) + (k + 1) * P by
        push_cast; rw [← hr1]; push_cast; ring,
      headOf_eval _ _ hP, hr1, headAt_P hP hPe hw]

/-- The visit count of the path of a normal word is the colour count `wcol` of (N3). -/
theorem visits_wq (hP : 0 < P) (hPe : Even P) (hw : IsNormalWord ρ P s e u) {r : ℕ}
    (hr : r < P) (k : ℤ) :
    visits (pathOf (wq e u) P s) ((r : ℤ) + k * P) = wcol e u P s r :=
  visits_pathOf (wq e u) P s hP (fun _ _ hr hr' _ hj => wq_far hP hPe hw hr hr' hj) hr k

theorem turnHead_ne (h : Fin 4) : h - 1 ≠ h + 1 := by
  revert h
  decide

/-- A heading path that turns by `b` at time `t` has turn `b` at `t`. -/
theorem hTurn_of_turn {h : ℤ → Fin 4} {t : ℤ} {b : Bool} (H : h (t + 1) = turnHead b (h t)) :
    hTurn h t = b := by
  unfold hTurn
  rw [H]
  cases b
  · simp only [turnHead, Bool.false_eq_true, ite_false]
    exact decide_eq_false (turnHead_ne _)
  · simp only [turnHead, ↓reduceIte, decide_true]

/-- The construction is a highway, starts at `(0,0)` heading up, and turns by the word. -/
theorem isHighway_pathOf (hP : 0 < P) (hPe : Even P) (hw : IsNormalWord ρ P s e u) :
    IsHighway ρ P s (pathOf (wq e u) P s) (headOf e u P) ∧ pathOf (wq e u) P s 0 = 0 ∧
      headOf e u P 0 = 0 ∧ ∀ t : ℤ, hTurn (headOf e u P) t = wtau e u (t % (P : ℤ)).toNat := by
  -- the turn of every step, before the rule is applied
  have hstep : ∀ t : ℤ, headOf e u P (t + 1) =
      turnHead (wtau e u (t % (P : ℤ)).toNat) (headOf e u P t) := by
    intro t
    obtain ⟨r, k, hr, rfl⟩ := decomp hP t
    rw [headOf_succ hP hPe hw hr, headOf_eval _ _ hr, emod_toNat_eval hr, headAt_succ]
  refine ⟨⟨hP, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- s ≠ 0: s.2 < walkY u 0 = 0
    intro h0
    have := hw.N2 0 (by have := two_mul_half hPe; omega)
    rw [h0] at this
    simp only [Prod.snd_zero, walkY, lt_self_iff_false] at this
  · -- per_pos
    intro t
    obtain ⟨r, k, hr, rfl⟩ := decomp hP t
    rw [show (r : ℤ) + k * P + P = r + (k + 1) * P by ring, pathOf_eval _ s hr,
      pathOf_eval _ s hr, add_smul, one_smul, add_assoc]
  · -- per_head
    intro t
    obtain ⟨r, k, hr, rfl⟩ := decomp hP t
    rw [show (r : ℤ) + k * P + P = r + (k + 1) * P by ring, headOf_eval _ _ hr,
      headOf_eval _ _ hr]
  · -- move
    intro t
    obtain ⟨r, k, hr, rfl⟩ := decomp hP t
    rw [pathOf_succ hP hPe hw hr, headOf_succ hP hPe hw hr, pathOf_eval _ s hr, wq_succ]
    abel
  · -- turn: the visit count is the colour count of (N3)
    intro t
    rw [hstep t]
    congr 2
    obtain ⟨r, k, hr, rfl⟩ := decomp hP t
    rw [emod_toNat_eval hr, visits_wq hP hPe hw hr]
    exact hw.N3 r hr
  · -- the ant starts at (0,0)
    have h0 := pathOf_eval (wq e u) s hP 0
    rw [Nat.cast_zero, zero_mul, add_zero, zero_smul, add_zero] at h0
    rw [h0]
    rfl
  · -- heading up at time 0
    have h0 := headOf_eval e u hP 0
    rw [Nat.cast_zero, zero_mul, add_zero] at h0
    rw [h0]
    rfl
  · intro t
    exact hTurn_of_turn (hstep t)

end normal

end Converse

/-- Theorem A, "<=": every normal word is the period of a highway, with the ant at `(0,0)`
heading up at time 0, whose turns are the turns of the word.
(`hs` is not used: (N1) and (N2) already give everything needed about `s`.) -/
theorem highway_of_normalWord {ρ : Rule} {P : ℕ} {s : Cell} {e u : ℕ → Bool}
    (hP : 0 < P) (hPe : Even P) (hs : s ∈ shifts P) (hw : IsNormalWord ρ P s e u) :
    ∃ (p : ℤ → Cell) (h : ℤ → Fin 4), IsHighway ρ P s p h ∧ p 0 = 0 ∧ h 0 = 0 ∧
      ∀ t : ℤ, hTurn h t = wtau e u (t % (P : ℤ)).toNat :=
  ⟨Converse.pathOf (wq e u) P s, Converse.headOf e u P, Converse.isHighway_pathOf hP hPe hw⟩

end AntHighway
