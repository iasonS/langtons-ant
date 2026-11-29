import AntHighway.Normal

/-!
# Basic facts about abstract highways (PROOF.md sections 0, 1 and 9)
-/

namespace AntHighway

variable {ρ : Rule} {P : ℕ} {s : Cell} {p : ℤ → Cell} {h : ℤ → Fin 4}

/-! ## Helpers about unit steps and turns -/

/-- Every unit step has l1 norm 1. -/
theorem dir_l1_norm (a : Fin 4) : |(dir a).1| + |(dir a).2| = 1 := by
  fin_cases a <;> simp [dir]

/-- Two consecutive moves with one turn in between: one is horizontal, the other vertical,
so their sum changes each coordinate by exactly `± 1`. -/
theorem dir_add_dir_turnHead (r : Bool) (a : Fin 4) :
    ((dir a).1 + (dir (turnHead r a)).1 = 1 ∨ (dir a).1 + (dir (turnHead r a)).1 = -1) ∧
    ((dir a).2 + (dir (turnHead r a)).2 = 1 ∨ (dir a).2 + (dir (turnHead r a)).2 = -1) := by
  revert r a; decide

/-- A turn flips the parity of the heading. -/
theorem turnHead_val_mod_two (r : Bool) (x : Fin 4) :
    (turnHead r x).val % 2 = (x.val + 1) % 2 := by
  revert r x; decide

namespace IsHighway

theorem per_pos_mul (H : IsHighway ρ P s p h) (t k : ℤ) : p (t + k * P) = p t + k • s := by
  induction k with
  | zero => simp
  | succ i ih =>
    rw [show t + ((i : ℤ) + 1) * P = t + (i : ℤ) * P + P by ring, H.per_pos, ih, add_smul,
      one_smul, add_assoc]
  | pred i ih =>
    have e := H.per_pos (t + (-(i : ℤ) - 1) * P)
    rw [show t + (-(i : ℤ) - 1) * P + P = t + -(i : ℤ) * P by ring, ih] at e
    rw [sub_smul, one_smul, add_sub, e, add_sub_cancel_right]

theorem per_head_mul (H : IsHighway ρ P s p h) (t k : ℤ) : h (t + k * P) = h t := by
  induction k with
  | zero => simp
  | succ i ih => rw [show t + ((i : ℤ) + 1) * P = t + (i : ℤ) * P + P by ring, H.per_head, ih]
  | pred i ih =>
    have e := H.per_head (t + (-(i : ℤ) - 1) * P)
    rw [show t + (-(i : ℤ) - 1) * P + P = t + -(i : ℤ) * P by ring, ih] at e
    exact e.symm

/-- In `n` steps the ant moves at most `n` in l1 norm. -/
theorem l1_dist_le (H : IsHighway ρ P s p h) (t : ℤ) (n : ℕ) :
    |(p (t + n)).1 - (p t).1| + |(p (t + n)).2 - (p t).2| ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show t + ((n + 1 : ℕ) : ℤ) = t + n + 1 by push_cast; ring, H.move (t + n)]
    have hd := dir_l1_norm (h (t + n + 1))
    have k1 := abs_add_le ((p (t + n)).1 - (p t).1) (dir (h (t + n + 1))).1
    have k2 := abs_add_le ((p (t + n)).2 - (p t).2) (dir (h (t + n + 1))).2
    simp only [Prod.fst_add, Prod.snd_add]
    rw [show (p (t + n)).1 + (dir (h (t + n + 1))).1 - (p t).1
        = (p (t + n)).1 - (p t).1 + (dir (h (t + n + 1))).1 by ring,
      show (p (t + n)).2 + (dir (h (t + n + 1))).2 - (p t).2
        = (p (t + n)).2 - (p t).2 + (dir (h (t + n + 1))).2 by ring]
    push_cast
    linarith

/-- Earlier visits of a cell are less than `P * P` steps back (PROOF.md section 9). -/
theorem visit_window (H : IsHighway ρ P s p h) {t t' : ℤ} (hlt : t' < t) (heq : p t' = p t) :
    t - t' < (P : ℤ) * P := by
  have hP : (0 : ℤ) < P := by exact_mod_cast H.P_pos
  have hr0 : 0 ≤ (t - t') % P := Int.emod_nonneg _ hP.ne'
  have hrP : (t - t') % P < P := Int.emod_lt_of_pos _ hP
  have hdkr : (P : ℤ) * ((t - t') / P) + (t - t') % P = t - t' := Int.mul_ediv_add_emod _ _
  have hk0 : 0 ≤ (t - t') / P := Int.ediv_nonneg (by omega) hP.le
  set k := (t - t') / P with hk
  set r := (t - t') % P with hr
  -- `t = t' + r + k * P`, so the cell of `t` is the cell of `t' + r` moved by `k • s`
  have e1 : p t = p (t' + r) + k • s := by
    rw [← H.per_pos_mul]; congr 1; linarith
  -- the `r` steps from `t'` to `t' + r` move at most `r`
  have e2 := H.l1_dist_le t' r.toNat
  rw [Int.toNat_of_nonneg hr0] at e2
  have e3 : (p (t' + r)).1 - (p t').1 = -(k * s.1) ∧ (p (t' + r)).2 - (p t').2 = -(k * s.2) := by
    rw [heq, e1]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor <;> ring
  rw [e3.1, e3.2, abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg hk0] at e2
  -- `k • s` has l1 norm at least `k` because `s ≠ 0`
  have hs : 1 ≤ |s.1| + |s.2| := by
    have : s.1 ≠ 0 ∨ s.2 ≠ 0 := by
      by_contra hc
      rcases not_or.mp hc with ⟨h1, h2⟩
      exact H.s_ne (Prod.ext (not_not.mp h1) (not_not.mp h2))
    rcases this with h1 | h2
    · have := Int.one_le_abs h1; have := abs_nonneg s.2; linarith
    · have := Int.one_le_abs h2; have := abs_nonneg s.1; linarith
  have hkr : k ≤ r := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hkr hP.le]

theorem visits_finite (H : IsHighway ρ P s p h) (t : ℤ) :
    {t' : ℤ | t' < t ∧ p t' = p t}.Finite := by
  apply (Set.finite_Ico (t - (P : ℤ) * P) t).subset
  rintro t' ⟨hlt, heq⟩
  have := H.visit_window hlt heq
  constructor <;> omega

/-- The visit count as a count over a finite window. -/
theorem visits_eq_window (H : IsHighway ρ P s p h) (t : ℤ) :
    visits p t = ((Finset.Ico (t - (P : ℤ) * P) t).filter (fun t' => p t' = p t)).card := by
  unfold visits
  rw [← Set.ncard_coe_finset]
  congr 1
  ext t'
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨hlt, heq⟩
    have := H.visit_window hlt heq
    exact ⟨⟨by omega, hlt⟩, heq⟩
  · rintro ⟨⟨_, hlt⟩, heq⟩
    exact ⟨hlt, heq⟩

theorem visits_add_P (H : IsHighway ρ P s p h) (t : ℤ) : visits p (t + P) = visits p t := by
  unfold visits
  have : {t' : ℤ | t' < t + P ∧ p t' = p (t + P)} =
      (fun x => x + (P : ℤ)) '' {t' : ℤ | t' < t ∧ p t' = p t} := by
    ext t'
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hlt, heq⟩
      refine ⟨t' - P, ⟨by omega, ?_⟩, by ring⟩
      have e := H.per_pos (t' - P)
      rw [sub_add_cancel, heq, H.per_pos] at e
      exact (add_right_cancel e).symm
    · rintro ⟨x, ⟨hlt, heq⟩, rfl⟩
      exact ⟨by omega, by rw [H.per_pos, H.per_pos, heq]⟩
  rw [this, Set.ncard_image_of_injective _ (add_left_injective _)]

/-- The parity of the heading alternates from step to step. -/
theorem head_val_mod_two (H : IsHighway ρ P s p h) (t : ℤ) (n : ℕ) :
    (h (t + n)).val % 2 = ((h t).val + n) % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show t + ((n + 1 : ℕ) : ℤ) = t + n + 1 by push_cast; ring, H.turn,
      turnHead_val_mod_two]
    omega

/-- Lemma 1: the period is even. -/
theorem even_P (H : IsHighway ρ P s p h) : Even P := by
  have := H.head_val_mod_two 0 P
  rw [H.per_head] at this
  rw [Nat.even_iff]
  omega

/-- Over `2 m` steps each coordinate changes by a sum of `m` terms `± 1`: at most `m` in size
and of the parity of `m`. -/
theorem disp_two_mul (H : IsHighway ρ P s p h) (t : ℤ) (m : ℕ) :
    -(m : ℤ) ≤ (p (t + 2 * m)).1 - (p t).1 ∧ (p (t + 2 * m)).1 - (p t).1 ≤ m ∧
      ((p (t + 2 * m)).1 - (p t).1 + m) % 2 = 0 ∧
    -(m : ℤ) ≤ (p (t + 2 * m)).2 - (p t).2 ∧ (p (t + 2 * m)).2 - (p t).2 ≤ m ∧
      ((p (t + 2 * m)).2 - (p t).2 + m) % 2 = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 := H.move (t + 2 * m)
    have e2 := H.move (t + 2 * m + 1)
    have e3 := H.turn (t + 2 * m + 1)
    have d := dir_add_dir_turnHead (ρ.turnR (visits p (t + 2 * m + 1))) (h (t + 2 * m + 1))
    rw [← e3] at d
    have q : t + 2 * ((m + 1 : ℕ) : ℤ) = t + 2 * m + 1 + 1 := by push_cast; ring
    rw [q, e2, e1]
    simp only [Prod.fst_add, Prod.snd_add]
    omega

/-- The shift is the displacement over `2 * (P / 2) = P` steps. -/
theorem shift_eq_disp (H : IsHighway ρ P s p h) : s = p (0 + 2 * ((P / 2 : ℕ) : ℤ)) - p 0 := by
  obtain ⟨M, hM⟩ := H.even_P
  have : 2 * ((P / 2 : ℕ) : ℤ) = P := by omega
  rw [this, H.per_pos, add_sub_cancel_left]

/-- Lemma 1: both coordinates of the shift have the parity of `P / 2`. -/
theorem shift_parity (H : IsHighway ρ P s p h) :
    (s.1 + ((P / 2 : ℕ) : ℤ)) % 2 = 0 ∧ (s.2 + ((P / 2 : ℕ) : ℤ)) % 2 = 0 := by
  have e := H.shift_eq_disp
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Prod.fst_sub, Prod.snd_sub] at e1 e2
  have k := H.disp_two_mul 0 (P / 2)
  omega

/-- Lemma 1: both coordinates of the shift are at most `P / 2` in size. -/
theorem shift_bound (H : IsHighway ρ P s p h) :
    |s.1| ≤ ((P / 2 : ℕ) : ℤ) ∧ |s.2| ≤ ((P / 2 : ℕ) : ℤ) := by
  have e := H.shift_eq_disp
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [Prod.fst_sub, Prod.snd_sub] at e1 e2
  have k := H.disp_two_mul 0 (P / 2)
  exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

end IsHighway

/-- Membership in `shifts P`, spelled out. -/
theorem mem_shifts {P : ℕ} {s : Cell} :
    s ∈ shifts P ↔ 0 ≤ s.1 ∧ s.1 ≤ ((P / 2 : ℕ) : ℤ) ∧ (s.1 + ((P / 2 : ℕ) : ℤ)) % 2 = 0 ∧
      1 ≤ -s.2 ∧ -s.2 ≤ ((P / 2 : ℕ) : ℤ) ∧ (s.2 + ((P / 2 : ℕ) : ℤ)) % 2 = 0 := by
  obtain ⟨x, y⟩ := s
  -- `shifts` coerces its two `List ℕ` to `List ℤ` through the list monad
  simp only [shifts, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_filter,
    List.mem_map, List.mem_range, List.mem_singleton, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨n, ⟨hn1, hn2⟩, rfl⟩, b, ⟨m, ⟨hm1, hm2, hm3⟩, rfl⟩, rfl, rfl⟩
    omega
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨x, ⟨x.toNat, ⟨?_, ?_⟩, ?_⟩, -y, ⟨(-y).toNat, ⟨?_, ?_, ?_⟩, ?_⟩, rfl, neg_neg y⟩ <;>
      omega

/-- Sanity check of the case list: 12,051 cases below 104 (PROOF.md section 3). -/
theorem casesBelow104_length : casesBelow104.length = 12051 := by
  decide +kernel

/-- Sanity check: 702 cases at 104. -/
theorem shifts_104_length : (shifts 104).length = 702 := by
  decide +kernel

end AntHighway
