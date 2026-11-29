import AntHighway.Basic

/-!
# Theorem A, from highways to normal words (PROOF.md section 5, "=>")
-/

namespace AntHighway

variable {ρ : Rule} {P : ℕ} {s : Cell} {p : ℤ → Cell} {h : ℤ → Fin 4}

/-- Bit `e m` of a path: move `2m` goes right. -/
def eOf (p : ℤ → Cell) (m : ℕ) : Bool := decide ((p (2 * (m : ℤ) + 1)).1 = (p (2 * (m : ℤ))).1 + 1)

/-- Bit `u m` of a path: move `2m+1` goes up (y grows down). -/
def uOf (p : ℤ → Cell) (m : ℕ) : Bool :=
  decide ((p (2 * (m : ℤ) + 2)).2 = (p (2 * (m : ℤ) + 1)).2 - 1)

/-! ## Counting times block by block -/

/-- The times in `[-(n P), 0)` at which `g` hits `z`, counted block by block:
block `j` (`1 ≤ j ≤ n`) is `[-(j P), -(j P) + P)`. -/
theorem nf_card_filter_Ico_neg_blocks (g : ℤ → Cell) (z : Cell) (P : ℕ) : ∀ n : ℕ,
    ((Finset.Ico (-((n : ℤ) * P)) 0).filter (fun t => g t = z)).card =
      ∑ j ∈ Finset.Icc 1 n,
        ((Finset.range P).filter (fun r' : ℕ => g ((r' : ℤ) - (j : ℤ) * P) = z)).card
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), ← nf_card_filter_Ico_neg_blocks g z P n]
    have hN : (0 : ℤ) ≤ (n : ℤ) * P := by positivity
    have e1 : ((n + 1 : ℕ) : ℤ) * P = (n : ℤ) * P + P := by push_cast; ring
    have hsplit : Finset.Ico (-(((n + 1 : ℕ) : ℤ) * P)) 0 =
        Finset.Ico (-(((n + 1 : ℕ) : ℤ) * P)) (-((n : ℤ) * P)) ∪
          Finset.Ico (-((n : ℤ) * P)) 0 := by
      rw [Finset.Ico_union_Ico_eq_Ico] <;> omega
    have hblock : ((Finset.Ico (-(((n + 1 : ℕ) : ℤ) * P)) (-((n : ℤ) * P))).filter
        (fun t => g t = z)).card =
        ((Finset.range P).filter (fun r' : ℕ => g ((r' : ℤ) - ((n + 1 : ℕ) : ℤ) * P) = z)).card := by
      apply Finset.card_nbij' (fun t : ℤ => (t + ((n + 1 : ℕ) : ℤ) * P).toNat)
        (fun r' : ℕ => (r' : ℤ) - ((n + 1 : ℕ) : ℤ) * P)
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ht ⊢
        refine ⟨by omega, ?_⟩
        rw [show (((t + ((n + 1 : ℕ) : ℤ) * P).toNat : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) * P = t by
          omega]
        exact ht.2
      · intro r' hr'
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hr' ⊢
        exact ⟨⟨by omega, by omega⟩, hr'.2⟩
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht
        dsimp only
        omega
      · intro r' _
        dsimp only
        omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)), hblock]
    omega

namespace IsHighway

/-- The turn taken at `t` is the letter read at `t`. -/
theorem nf_hTurn_eq_turnR (H : IsHighway ρ P s p h) (t : ℤ) :
    hTurn h t = ρ.turnR (visits p t) := by
  unfold hTurn
  rw [H.turn t]
  generalize ρ.turnR (visits p t) = b
  generalize h t = k
  revert k
  cases b <;> decide

/-- The turns are `P`-periodic. -/
theorem nf_hTurn_add_mul (H : IsHighway ρ P s p h) (t k : ℤ) :
    hTurn h (t + k * P) = hTurn h t := by
  unfold hTurn
  rw [show t + k * P + 1 = (t + 1) + k * P by ring, H.per_head_mul, H.per_head_mul]

/-- At a height record the ant came in going up (step (1)). -/
theorem nf_head_zero (H : IsHighway ρ P s p h) (h0 : p 0 = 0)
    (hrec : ∀ t' : ℤ, t' < 0 → 0 < (p t').2) : h 0 = 0 := by
  have hm := H.move (-1)
  rw [show (-1 : ℤ) + 1 = 0 by norm_num, h0] at hm
  have hy := congrArg Prod.snd hm
  simp only [Prod.snd_zero, Prod.snd_add] at hy
  have hr := hrec (-1) (by norm_num)
  have key : ∀ k : Fin 4, (dir k).2 < 0 → k = 0 := by decide
  exact key (h 0) (by omega)

/-- Headings at even times are vertical. -/
theorem nf_head_even (H : IsHighway ρ P s p h) (hh0 : h 0 = 0) (m : ℕ) :
    h (2 * (m : ℤ)) = 0 ∨ h (2 * (m : ℤ)) = 2 := by
  induction m with
  | zero => simp [hh0]
  | succ m ih =>
    have e1 : (2 * ((m + 1 : ℕ) : ℤ)) = (2 * (m : ℤ) + 1) + 1 := by push_cast; ring
    rw [e1, H.turn, H.turn]
    generalize ρ.turnR (visits p (2 * (m : ℤ) + 1)) = b1
    generalize ρ.turnR (visits p (2 * (m : ℤ))) = b2
    rcases ih with h' | h' <;> rw [h'] <;> cases b1 <;> cases b2 <;> decide

/-- Headings at odd times are horizontal. -/
theorem nf_head_odd (H : IsHighway ρ P s p h) (hh0 : h 0 = 0) (m : ℕ) :
    h (2 * (m : ℤ) + 1) = 1 ∨ h (2 * (m : ℤ) + 1) = 3 := by
  rw [H.turn]
  generalize ρ.turnR (visits p (2 * (m : ℤ))) = b
  rcases H.nf_head_even hh0 m with h' | h' <;> rw [h'] <;> cases b <;> decide

/-- Move `2m` is horizontal, right iff `e m`. -/
theorem nf_head_hor (H : IsHighway ρ P s p h) (hh0 : h 0 = 0) (m : ℕ) :
    h (2 * (m : ℤ) + 1) = (if eOf p m then 1 else 3) ∧
      p (2 * (m : ℤ) + 1) = p (2 * (m : ℤ)) + ((if eOf p m then 1 else -1), 0) := by
  have mv := H.move (2 * (m : ℤ))
  unfold eOf
  rcases H.nf_head_odd hh0 m with hk | hk <;> rw [hk] at mv ⊢ <;> rw [mv] <;> simp [dir]

/-- Move `2m+1` is vertical, up iff `u m`. -/
theorem nf_head_ver (H : IsHighway ρ P s p h) (hh0 : h 0 = 0) (m : ℕ) :
    h (2 * (m : ℤ) + 2) = (if uOf p m then 0 else 2) ∧
      p (2 * (m : ℤ) + 2) = p (2 * (m : ℤ) + 1) + (0, (if uOf p m then -1 else 1)) := by
  have mv := H.move (2 * (m : ℤ) + 1)
  rw [show (2 * (m : ℤ) + 1 + 1) = 2 * (m : ℤ) + 2 by ring] at mv
  have hk : h (2 * (m : ℤ) + 2) = 0 ∨ h (2 * (m : ℤ) + 2) = 2 := by
    have := H.nf_head_even hh0 (m + 1)
    rwa [show (2 * ((m + 1 : ℕ) : ℤ)) = 2 * (m : ℤ) + 2 by push_cast; ring] at this
  unfold uOf
  rcases hk with hk | hk <;> rw [hk] at mv ⊢ <;> rw [mv] <;> simp [dir, sub_eq_add_neg]

/-- The heading at time `2m`: up at `0`, else up iff `u (m-1)`. -/
theorem nf_head_even_formula (H : IsHighway ρ P s p h) (hh0 : h 0 = 0) (m : ℕ) :
    h (2 * (m : ℤ)) = if (if m = 0 then true else uOf p (m - 1)) then 0 else 2 := by
  rcases m with _ | m
  · simp [hh0]
  · rw [show (2 * ((m + 1 : ℕ) : ℤ)) = 2 * (m : ℤ) + 2 by push_cast; ring,
      (H.nf_head_ver hh0 m).1]
    simp

/-- The path on `[0, ∞)` is the two interleaved walks. -/
theorem nf_walk (H : IsHighway ρ P s p h) (h0 : p 0 = 0) (hh0 : h 0 = 0) (m : ℕ) :
    p (2 * (m : ℤ)) = (walkX (eOf p) m, walkY (uOf p) m) ∧
      p (2 * (m : ℤ) + 1) = (walkX (eOf p) (m + 1), walkY (uOf p) m) := by
  induction m with
  | zero =>
    have hz := (H.nf_head_hor hh0 0).2
    simp only [Nat.cast_zero, mul_zero, zero_add] at hz ⊢
    rw [h0] at hz
    rw [hz, h0]
    simp [walkX, walkY, Prod.ext_iff]
  | succ m ih =>
    have e1 : (2 * ((m + 1 : ℕ) : ℤ)) = 2 * (m : ℤ) + 2 := by push_cast; ring
    have hv := (H.nf_head_ver hh0 m).2
    have hz := (H.nf_head_hor hh0 (m + 1)).2
    rw [e1] at hz ⊢
    have A : p (2 * (m : ℤ) + 2) = (walkX (eOf p) (m + 1), walkY (uOf p) (m + 1)) := by
      rw [hv, ih.2]; simp [walkY]
    refine ⟨A, ?_⟩
    rw [hz, A]; simp [walkX]

/-- `p r = q r` for every `r ≥ 0` (step (2)). -/
theorem nf_p_nat (H : IsHighway ρ P s p h) (h0 : p 0 = 0) (hh0 : h 0 = 0) (r : ℕ) :
    p r = wq (eOf p) (uOf p) r := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' r
  · have h1 : (2 * m) / 2 = m := by omega
    have h2 : (2 * m) % 2 = 0 := by omega
    unfold wq
    rw [h1, h2, add_zero]
    push_cast
    exact (H.nf_walk h0 hh0 m).1
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    unfold wq
    rw [h1, h2]
    push_cast
    exact (H.nf_walk h0 hh0 m).2

/-- The turn at every time `r ≥ 0` is `tau r` of the word (the case analysis on headings). -/
theorem nf_hTurn_nat (H : IsHighway ρ P s p h) (hh0 : h 0 = 0) (r : ℕ) :
    hTurn h r = wtau (eOf p) (uOf p) r := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' r
  · have h1 : (2 * m) / 2 = m := by omega
    have h2 : (2 * m) % 2 = 0 := by omega
    have hc : (((2 * m : ℕ) : ℤ)) = 2 * (m : ℤ) := by push_cast; ring
    unfold hTurn wtau
    rw [h1, h2, hc, ite_eq_left rfl, (H.nf_head_hor hh0 m).1, H.nf_head_even_formula hh0 m]
    generalize eOf p m = a
    generalize (if m = 0 then true else uOf p (m - 1)) = b
    cases a <;> cases b <;> decide
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    have hc : (((2 * m + 1 : ℕ) : ℤ)) = 2 * (m : ℤ) + 1 := by push_cast; ring
    unfold hTurn wtau
    rw [h1, h2, hc, show 2 * (m : ℤ) + 1 + 1 = 2 * (m : ℤ) + 2 by ring,
      (H.nf_head_hor hh0 m).1, (H.nf_head_ver hh0 m).1, ite_eq_right Nat.one_ne_zero]
    generalize eOf p m = a
    generalize uOf p m = b
    cases a <;> cases b <;> decide

/-- The earlier visits of a time `r ≥ 0` lie in `[-(P P), r)`. -/
theorem nf_visits_eq_Ico (H : IsHighway ρ P s p h) (r : ℕ) :
    visits p r = ((Finset.Ico (-((P : ℤ) * P)) (r : ℤ)).filter (fun t => p t = p r)).card := by
  unfold visits
  rw [← Set.ncard_coe_finset]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨hlt, heq⟩
    have := H.visit_window hlt heq
    exact ⟨⟨by omega, hlt⟩, heq⟩
  · rintro ⟨⟨_, hlt⟩, heq⟩
    exact ⟨hlt, heq⟩

/-- The count of step (6): for `r ≥ 0` (in particular `0 ≤ r < P`), the visits before `r` are
the start picture (earlier periods, at most `P` back by `visit_window`) plus the earlier visits
since time 0. -/
theorem nf_visits_eq_wcol (H : IsHighway ρ P s p h) (h0 : p 0 = 0) (hh0 : h 0 = 0) (r : ℕ) :
    visits p r = wcol (eOf p) (uOf p) P s r := by
  rw [H.nf_visits_eq_Ico r]
  have hsplit : Finset.Ico (-((P : ℤ) * P)) (r : ℤ) =
      Finset.Ico (-((P : ℤ) * P)) 0 ∪ Finset.Ico 0 (r : ℤ) := by
    have : (0 : ℤ) ≤ (P : ℤ) * P := by positivity
    rw [Finset.Ico_union_Ico_eq_Ico] <;> omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
    nf_card_filter_Ico_neg_blocks p (p r) P P]
  unfold wcol wB wF
  congr 1
  · -- the earlier periods: block `j` back is `F (q r + j s)`
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.filter_congr
    intro r' _
    rw [show ((r' : ℤ) - (j : ℤ) * P) = r' + (-(j : ℤ)) * P by ring, H.per_pos_mul,
      H.nf_p_nat h0 hh0, H.nf_p_nat h0 hh0, neg_smul, ← sub_eq_add_neg, sub_eq_iff_eq_add]
  · -- this period
    apply Finset.card_nbij' (fun t : ℤ => t.toNat) (fun r' : ℕ => (r' : ℤ))
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ht ⊢
      refine ⟨by omega, ?_⟩
      rw [← H.nf_p_nat h0 hh0, ← H.nf_p_nat h0 hh0, Int.toNat_of_nonneg ht.1.1]
      exact ht.2
    · intro r' hr'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hr' ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [H.nf_p_nat h0 hh0, H.nf_p_nat h0 hh0]
      exact hr'.2
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht
      dsimp only
      omega
    · intro r' _
      dsimp only
      omega

end IsHighway

/-- Theorem A, "=>": a highway whose shift is in `Q`, with the ant at `(0,0)` at time 0 and
time 0 a height record, gives a normal word (its bits are read off the path), its shift is one
of the cases, and its turns are the turns of that word. -/
theorem IsHighway.normalWord (H : IsHighway ρ P s p h) (hQ : InQ s) (h0 : p 0 = 0)
    (hrec : ∀ t' : ℤ, t' < 0 → 0 < (p t').2) :
    s ∈ shifts P ∧ IsNormalWord ρ P s (eOf p) (uOf p) ∧
      ∀ t : ℤ, hTurn h t = wtau (eOf p) (uOf p) (t % (P : ℤ)).toNat := by
  have hh0 := H.nf_head_zero h0 hrec
  obtain ⟨k, hk⟩ := H.even_P
  have hP := H.P_pos
  have hpP : p P = s := by
    have := H.per_pos 0
    rw [zero_add, h0, zero_add] at this
    exact this
  -- (7) the turns, at every time
  have hT : ∀ t : ℤ, hTurn h t = wtau (eOf p) (uOf p) (t % (P : ℤ)).toNat := by
    intro t
    have hPz : (0 : ℤ) < P := by exact_mod_cast hP
    have h1 := Int.emod_nonneg t (ne_of_gt hPz)
    have e : hTurn h t = hTurn h (t % P) := by
      conv_lhs => rw [← Int.emod_add_ediv_mul t P]
      exact H.nf_hTurn_add_mul _ _
    rw [e, ← H.nf_hTurn_nat hh0, Int.toNat_of_nonneg h1]
  -- (3) the shift is a case
  have hs : s ∈ shifts P := by
    rw [mem_shifts]
    obtain ⟨hb1, hb2⟩ := H.shift_bound
    obtain ⟨hp1, hp2⟩ := H.shift_parity
    obtain ⟨hq1, hq2⟩ := hQ
    have a1 := abs_le.mp hb1
    have a2 := abs_le.mp hb2
    exact ⟨hq1, by omega, hp1, by omega, by omega, hp2⟩
  -- (4) N1
  have hwalkM := (H.nf_walk h0 hh0 (P / 2)).1
  rw [show (2 * ((P / 2 : ℕ) : ℤ)) = (P : ℤ) by omega, hpP] at hwalkM
  have hN1u : uOf p (P / 2 - 1) = true := by
    have hv := (H.nf_head_ver hh0 (P / 2 - 1)).1
    rw [show (2 * ((P / 2 - 1 : ℕ) : ℤ) + 2) = (P : ℤ) by omega] at hv
    have hhP : h P = 0 := by
      have := H.per_head 0
      rw [zero_add] at this
      rw [this, hh0]
    rw [hhP] at hv
    revert hv
    cases uOf p (P / 2 - 1) <;> decide
  -- (5) N2
  have hN2 : ∀ m, m < P / 2 → s.2 < walkY (uOf p) m := by
    intro m hm
    have hw := (H.nf_walk h0 hh0 m).1
    have hper := H.per_pos (2 * (m : ℤ) - P)
    rw [show 2 * (m : ℤ) - P + P = 2 * m by ring, hw] at hper
    have hr := hrec (2 * (m : ℤ) - P) (by omega)
    have := congrArg Prod.snd hper
    simp only [Prod.snd_add] at this
    omega
  -- (6) N3
  have hN3 : ∀ r, r < P → wtau (eOf p) (uOf p) r = ρ.turnR (wcol (eOf p) (uOf p) P s r) := by
    intro r _
    rw [← H.nf_hTurn_nat hh0, H.nf_hTurn_eq_turnR, H.nf_visits_eq_wcol h0 hh0 r]
  exact ⟨hs, ⟨by rw [hwalkM], by rw [hwalkM], hN1u, hN2, hN3⟩, hT⟩

end AntHighway
