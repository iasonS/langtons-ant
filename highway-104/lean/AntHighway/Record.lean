import AntHighway.Basic

/-!
# Time shifts, translations, and the height record (PROOF.md section 4)
-/

namespace AntHighway

variable {ρ : Rule} {P : ℕ} {s : Cell} {p : ℤ → Cell} {h : ℤ → Fin 4}

/-- Starting the clock at `t₀` and moving the plane by `- p t₀` keeps the visit counts:
`t' ↦ t' + t₀` maps the earlier visits of the new path onto those of the old one. -/
theorem visits_shift_time (p : ℤ → Cell) (t₀ t : ℤ) :
    visits (fun t => p (t + t₀) - p t₀) t = visits p (t + t₀) := by
  unfold visits
  apply Set.ncard_congr (fun a _ => a + t₀)
  · rintro a ⟨ha1, ha2⟩
    exact ⟨by omega, sub_left_inj.1 ha2⟩
  · intro a b _ _ hab
    omega
  · rintro b ⟨hb1, hb2⟩
    refine ⟨b - t₀, ⟨by omega, ?_⟩, by ring⟩
    simp only [sub_add_cancel, hb2]

/-- Starting the clock at `t₀` and moving the plane so that the ant is at `(0,0)` keeps a
highway a highway. -/
theorem IsHighway.shift_time (H : IsHighway ρ P s p h) (t₀ : ℤ) :
    IsHighway ρ P s (fun t => p (t + t₀) - p t₀) (fun t => h (t + t₀)) where
  P_pos := H.P_pos
  s_ne := H.s_ne
  per_pos t := by
    rw [show t + (P : ℤ) + t₀ = t + t₀ + P by ring, H.per_pos (t + t₀)]
    abel
  per_head t := by
    rw [show t + (P : ℤ) + t₀ = t + t₀ + P by ring, H.per_head (t + t₀)]
  move t := by
    rw [show t + 1 + t₀ = t + t₀ + 1 by ring, H.move (t + t₀)]
    abel
  turn t := by
    rw [visits_shift_time, show t + 1 + t₀ = t + t₀ + 1 by ring]
    exact H.turn (t + t₀)

theorem hTurn_shift_time (h : ℤ → Fin 4) (t₀ t : ℤ) :
    hTurn (fun t => h (t + t₀)) t = hTurn h (t + t₀) := by
  simp only [hTurn, show t + 1 + t₀ = t + t₀ + 1 by ring]

/-- The height `y` of a highway with a climbing shift is bounded below over one period and
`y (r + k P) = y r + k s.2`; so far enough back in time the ant is lower than at time `0`. -/
theorem IsHighway.lower_far_back (H : IsHighway ρ P s p h) (hs : s.2 < 0) :
    ∃ L : ℤ, ∀ t : ℤ, t < L → (p 0).2 < (p t).2 := by
  have hP : (0 : ℤ) < P := by exact_mod_cast H.P_pos
  -- a lower bound of `y` over one period `[0, P)`
  obtain ⟨A, hA⟩ : ∃ A : ℤ, ∀ r : ℤ, 0 ≤ r → r < P → A ≤ (p r).2 := by
    obtain ⟨A, hA⟩ := ((Set.finite_Ico (0 : ℤ) P).image (fun r => (p r).2)).bddBelow
    exact ⟨A, fun r h0 h1 => hA ⟨r, ⟨h0, h1⟩, rfl⟩⟩
  have hA0 : A ≤ (p 0).2 := hA 0 le_rfl hP
  refine ⟨(A - (p 0).2) * P, fun t ht => ?_⟩
  have hdec : t % (P : ℤ) + t / P * P = t := Int.emod_add_ediv_mul t P
  have hr0 : 0 ≤ t % (P : ℤ) := Int.emod_nonneg t hP.ne'
  have hr1 : t % (P : ℤ) < P := Int.emod_lt_of_pos t hP
  set r := t % (P : ℤ) with hr
  set k := t / (P : ℤ) with hk
  have hkA : k < A - (p 0).2 := by
    by_contra hkA
    have hkA' := not_lt.1 hkA
    nlinarith
  have hk1 : k ≤ A - (p 0).2 - 1 := by omega
  have hyt : (p t).2 = (p r).2 + k * s.2 := by
    have e := H.per_pos_mul r k
    rw [hdec] at e
    rw [e, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  have hAr := hA r hr0 hr1
  rw [hyt]
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ -k by omega) (show (0 : ℤ) ≤ -(s.2 + 1) by omega)]

/-- Lemma 4: if the ant climbs (`s.2 < 0`, y grows down), some time is a height record:
strictly higher than at every earlier time. -/
theorem IsHighway.exists_record (H : IsHighway ρ P s p h) (hs : s.2 < 0) :
    ∃ t₀ : ℤ, ∀ t' : ℤ, t' < t₀ → (p t₀).2 < (p t').2 := by
  obtain ⟨L, hL⟩ := H.lower_far_back hs
  -- the first time at which the ant is at least as high as at time `0`
  obtain ⟨t₀, ht₀, hmin⟩ := Int.exists_least_of_bdd (P := fun t => (p t).2 ≤ (p 0).2)
    ⟨L, fun z hz => by
      by_contra hlt
      exact absurd hz (not_le.2 (hL z (not_le.1 hlt)))⟩
    ⟨0, le_rfl⟩
  refine ⟨t₀, fun t' ht' => ?_⟩
  have hnot : ¬ (p t').2 ≤ (p 0).2 := fun hle => absurd (hmin t' hle) (not_le.2 ht')
  exact lt_of_le_of_lt ht₀ (not_le.1 hnot)

end AntHighway
