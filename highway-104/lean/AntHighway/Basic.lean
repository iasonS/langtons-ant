import AntHighway.Normal

/-!
# Basic facts about abstract highways (PROOF.md sections 0, 1 and 9)

Also the helpers that the other proof files share: turns of heading paths (`hTurn_of_turn`),
two facts about rules, periodicity iterated (`per_mul`), times written as `r + k P`
(`exists_decomp`), and visit counts as finite counts (`visits_eq_card`,
`card_filter_Ico_blocks`).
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

/-- A quarter turn of the heading commutes with the ant's turn. -/
theorem turnHead_add_one (r : Bool) (x : Fin 4) : turnHead r (x + 1) = turnHead r x + 1 := by
  cases r <;>
    simp only [turnHead, Bool.false_eq_true, ↓reduceIte, sub_add_cancel, add_sub_cancel_right]

/-- An L turn and an R turn never give the same heading. -/
theorem turnHead_ne (x : Fin 4) : x - 1 ≠ x + 1 := by
  revert x
  decide

/-- A heading path that turns by `b` at time `t` has turn `b` at `t`. -/
theorem hTurn_of_turn {t : ℤ} {b : Bool} (hb : h (t + 1) = turnHead b (h t)) :
    hTurn h t = b := by
  unfold hTurn
  rw [hb]
  cases b
  · simp only [turnHead, Bool.false_eq_true, ite_false]
    exact decide_eq_false (turnHead_ne _)
  · simp only [turnHead, ↓reduceIte, decide_true]

/-! ## Rules -/

/-- A rule has at least one colour. -/
theorem rule_n_pos (ρ : Rule) : 0 < ρ.n := by
  unfold Rule.n
  cases h : ρ.turns with
  | nil => exact absurd h ρ.ne
  | cons a l => simp

/-- The letter only depends on the colour modulo `n`. -/
theorem turnR_mod (ρ : Rule) (c : ℕ) : ρ.turnR (c % ρ.n) = ρ.turnR c := by
  unfold Rule.turnR
  rw [Nat.mod_mod]

/-! ## Periodicity, and times written as `r + k P` -/

/-- Periodicity iterated `k` times, for any integer `k`: if `f (t + P) = f t + a` for all `t`,
then `f (t + k P) = f t + k • a`. -/
theorem per_mul {α : Type*} [AddCommGroup α] {f : ℤ → α} {a : α}
    (hper : ∀ t : ℤ, f (t + P) = f t + a) (t k : ℤ) : f (t + k * P) = f t + k • a := by
  induction k using Int.induction_on with
  | zero => rw [zero_mul, add_zero, zero_smul, add_zero]
  | succ k ih =>
    rw [show t + ((k : ℤ) + 1) * P = (t + k * P) + P by ring, hper, ih, add_smul, one_smul,
      add_assoc]
  | pred k ih =>
    have e := hper (t + (-(k : ℤ) - 1) * P)
    rw [show t + (-(k : ℤ) - 1) * P + P = t + -(k : ℤ) * P by ring, ih] at e
    rw [eq_sub_of_add_eq e.symm, sub_smul, one_smul]
    abel

/-- Every time is `r + k P` with `r < P`. -/
theorem exists_decomp (hP : 0 < P) (t : ℤ) :
    ∃ (r : ℕ) (k : ℤ), r < P ∧ t = (r : ℤ) + k * P := by
  have h1 := Int.emod_lt_of_pos t (show (0 : ℤ) < P by omega)
  have h2 := Int.emod_nonneg t (show (P : ℤ) ≠ 0 by omega)
  have h3 := Int.emod_add_mul_ediv t P
  refine ⟨(t % (P : ℤ)).toNat, t / P, ?_, ?_⟩
  · omega
  · rw [Int.toNat_of_nonneg h2]
    linarith [mul_comm (t / (P : ℤ)) (P : ℤ)]

/-- The remainder of `r + k P` (`r < P`) is `r`. -/
theorem emod_toNat_eval {r : ℕ} (hr : r < P) (k : ℤ) :
    (((r : ℤ) + k * P) % (P : ℤ)).toNat = r := by
  rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.toNat_natCast r

/-- The quotient of `r + k P` (`r < P`) is `k`. -/
theorem ediv_eval {r : ℕ} (hr : r < P) (k : ℤ) : ((r : ℤ) + k * P) / (P : ℤ) = k := by
  rw [Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  exact zero_add k

/-! ## Visit counts -/

/-- Moving the plane by an injective map keeps the visit counts. -/
theorem visits_comp_injective {f : Cell → Cell} (hf : Function.Injective f) (p : ℤ → Cell)
    (t : ℤ) : visits (fun t => f (p t)) t = visits p t := by
  simp only [visits, hf.eq_iff]

/-- Visit counts repeat with the period along any path with `p (t + P) = p t + s`. -/
theorem visits_add_P (hper : ∀ t : ℤ, p (t + P) = p t + s) (t : ℤ) :
    visits p (t + P) = visits p t := by
  unfold visits
  have hset : {t' : ℤ | t' < t + P ∧ p t' = p (t + P)} =
      (fun u => u + (P : ℤ)) '' {t' : ℤ | t' < t ∧ p t' = p t} := by
    ext t'
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hlt, heq⟩
      refine ⟨t' - P, ⟨by omega, ?_⟩, by ring⟩
      have e := hper (t' - P)
      rw [sub_add_cancel, heq, hper] at e
      exact (add_right_cancel e).symm
    · rintro ⟨u, ⟨hlt, heq⟩, rfl⟩
      exact ⟨by omega, by rw [hper, hper, heq]⟩
  rw [hset, Set.ncard_image_of_injective _ (add_left_injective _)]

/-- The times in `[a, a + n)` at which `g` is at `z`, counted from `a`. -/
theorem card_filter_Ico_eq_range (g : ℤ → Cell) (z : Cell) (a : ℤ) (n : ℕ) :
    ((Finset.Ico a (a + n)).filter (fun t => g t = z)).card =
      ((Finset.range n).filter (fun r : ℕ => g (r + a) = z)).card := by
  apply Finset.card_nbij' (fun t => (t - a).toNat) (fun r : ℕ => (r : ℤ) + a)
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq, Finset.mem_range] at ht ⊢
    refine ⟨by omega, ?_⟩
    rw [show (((t - a).toNat : ℕ) : ℤ) + a = t by omega]
    exact ht.2
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq, Finset.mem_range] at hr ⊢
    exact ⟨⟨by omega, by omega⟩, hr.2⟩
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at ht
    simp only
    omega
  · intro r _
    simp only [add_sub_cancel_right, Int.toNat_natCast]

/-- The times in `[(K - J) P, K P)` at which `g` is at `z`, counted block by block:
block `j` (`1 ≤ j ≤ J`) is `[(K - j) P, (K - j) P + P)`. -/
theorem card_filter_Ico_blocks (g : ℤ → Cell) (z : Cell) (P : ℕ) (K : ℤ) (J : ℕ) :
    ((Finset.Ico ((K - J) * P) (K * P)).filter (fun t => g t = z)).card =
      ∑ j ∈ Finset.Icc 1 J,
        ((Finset.range P).filter (fun r : ℕ => g (r + (K - j) * P) = z)).card := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    have hPnn : (0 : ℤ) ≤ P := Nat.cast_nonneg P
    have hJnn : (0 : ℤ) ≤ (J : ℤ) * P := mul_nonneg (Nat.cast_nonneg J) hPnn
    have h1 : (K - ((J + 1 : ℕ) : ℤ)) * P ≤ (K - J) * P := by push_cast; nlinarith
    have h2 : (K - (J : ℤ)) * P ≤ K * P := by nlinarith
    have hb : ((Finset.Ico ((K - ((J + 1 : ℕ) : ℤ)) * P) ((K - J) * P)).filter
        (fun t => g t = z)).card =
        ((Finset.range P).filter (fun r : ℕ => g (r + (K - ((J + 1 : ℕ) : ℤ)) * P) = z)).card := by
      rw [show (K - (J : ℤ)) * P = (K - ((J + 1 : ℕ) : ℤ)) * P + ((P : ℕ) : ℤ) by
        push_cast; ring]
      exact card_filter_Ico_eq_range g z _ P
    rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)), hb, add_comm]

namespace IsHighway

/-- Periodicity of the path, iterated `k` times. -/
theorem per_pos_mul (H : IsHighway ρ P s p h) (t k : ℤ) : p (t + k * P) = p t + k • s :=
  per_mul H.per_pos t k

/-- Periodicity of the headings, iterated `k` times. -/
theorem per_head_mul (H : IsHighway ρ P s p h) (t k : ℤ) : h (t + k * P) = h t := by
  have e := per_mul (f := h) (a := (0 : Fin 4)) (fun t => by rw [H.per_head, add_zero]) t k
  rwa [smul_zero, add_zero] at e

/-- The turn taken at `t` is the letter read at `t`. -/
theorem hTurn_eq_turnR (H : IsHighway ρ P s p h) (t : ℤ) : hTurn h t = ρ.turnR (visits p t) :=
  hTurn_of_turn (H.turn t)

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

/-- Two visits of a cell are less than `P * P` steps apart (PROOF.md section 9). -/
theorem visit_window (H : IsHighway ρ P s p h) {t t' : ℤ} (heq : p t' = p t) :
    t - t' < (P : ℤ) * P := by
  have hP : (0 : ℤ) < P := by exact_mod_cast H.P_pos
  obtain ⟨r, k, hr, hdec⟩ := exists_decomp H.P_pos (t - t')
  -- `t = t' + r + k * P`, so the cell of `t` is the cell of `t' + r` moved by `k • s`
  have e1 : p t = p (t' + r) + k • s := by
    rw [← H.per_pos_mul]; congr 1; linarith
  -- the `r` steps from `t'` to `t' + r` move at most `r`
  have e2 := H.l1_dist_le t' r
  have e3 : (p (t' + r)).1 - (p t').1 = -(k * s.1) ∧ (p (t' + r)).2 - (p t').2 = -(k * s.2) := by
    rw [heq, e1]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor <;> ring
  rw [e3.1, e3.2, abs_neg, abs_neg, abs_mul, abs_mul] at e2
  -- `k • s` has l1 norm at least `|k|` because `s ≠ 0`
  have hs : 1 ≤ |s.1| + |s.2| := by
    have : s.1 ≠ 0 ∨ s.2 ≠ 0 := by
      by_contra hc
      rcases not_or.mp hc with ⟨h1, h2⟩
      exact H.s_ne (Prod.ext (not_not.mp h1) (not_not.mp h2))
    rcases this with h1 | h2
    · have := Int.one_le_abs h1; have := abs_nonneg s.2; linarith
    · have := Int.one_le_abs h2; have := abs_nonneg s.1; linarith
  have hkr : |k| ≤ r := by nlinarith [abs_nonneg k]
  have hrP : (r : ℤ) + 1 ≤ P := by exact_mod_cast hr
  nlinarith [le_abs_self k, mul_le_mul_of_nonneg_right (le_abs_self k) hP.le,
    mul_le_mul_of_nonneg_right hkr hP.le]

/-- The visit count as a count over a finite window: by `visit_window`, any window that starts
at most `P * P` steps back holds every earlier visit. -/
theorem visits_eq_card (H : IsHighway ρ P s p h) {a t : ℤ} (ha : a ≤ t - P * P) :
    visits p t = ((Finset.Ico a t).filter (fun t' => p t' = p t)).card := by
  unfold visits
  rw [← Set.ncard_coe_finset]
  congr 1
  ext t'
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨hlt, heq⟩
    have := H.visit_window heq
    exact ⟨⟨by omega, hlt⟩, heq⟩
  · rintro ⟨⟨_, hlt⟩, heq⟩
    exact ⟨hlt, heq⟩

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

end AntHighway
