import AntHighway.Basic

/-!
# Turning the plane (PROOF.md sections 2 and 3)
-/

namespace AntHighway

variable {ρ : Rule} {P : ℕ} {s : Cell} {p : ℤ → Cell} {h : ℤ → Fin 4}

theorem rot_dir (k : Fin 4) : rot (dir k) = dir (k + 1) := by
  fin_cases k <;> rfl

theorem rot_add (a b : Cell) : rot (a + b) = rot a + rot b := by
  simp only [rot, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, neg_add]

theorem rot_injective : Function.Injective rot := by
  intro a b hab
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [rot, Prod.mk.injEq, neg_inj] at hab
  obtain ⟨h2, h1⟩ := hab
  rw [h1, h2]

/-- `rot` is zero only at zero. -/
theorem rot_eq_zero_iff (z : Cell) : rot z = 0 ↔ z = 0 := by
  obtain ⟨x, y⟩ := z
  simp only [rot, Prod.mk_eq_zero, neg_eq_zero]
  exact and_comm

/-- A quarter turn of the heading commutes with the ant's turn. -/
theorem turnHead_add_one (r : Bool) (x : Fin 4) : turnHead r (x + 1) = turnHead r x + 1 := by
  cases r <;>
    simp only [turnHead, Bool.false_eq_true, ↓reduceIte, sub_add_cancel, add_sub_cancel_right]

/-- Turning the plane keeps the visit counts. -/
theorem visits_rot (p : ℤ → Cell) (t : ℤ) : visits (fun t => rot (p t)) t = visits p t := by
  simp only [visits, rot_injective.eq_iff]

/-- Lemma 2: a quarter turn of the plane keeps the rule and the turn word. -/
theorem IsHighway.rotate (H : IsHighway ρ P s p h) :
    IsHighway ρ P (rot s) (fun t => rot (p t)) (fun t => h t + 1) where
  P_pos := H.P_pos
  s_ne := fun hz => H.s_ne ((rot_eq_zero_iff s).1 hz)
  per_pos t := by
    simp only [H.per_pos t, rot_add]
  per_head t := by
    simp only [H.per_head t]
  move t := by
    simp only [H.move t, rot_add, rot_dir]
  turn t := by
    simp only [visits_rot, H.turn t, turnHead_add_one]

theorem hTurn_rotate (h : ℤ → Fin 4) (t : ℤ) : hTurn (fun t => h t + 1) t = hTurn h t := by
  simp only [hTurn, add_left_inj]

/-- `Fin.ofNat 4` turns a successor into `+ 1`. -/
theorem fin_ofNat_four_succ (k : ℕ) : Fin.ofNat 4 (k + 1) = Fin.ofNat 4 k + 1 := by
  apply Fin.ext
  simp only [Fin.ofNat, Fin.val_add]
  omega

/-- Lemma 2, `k` quarter turns. -/
theorem IsHighway.rotate_iter (H : IsHighway ρ P s p h) (k : ℕ) :
    IsHighway ρ P (rot^[k] s) (fun t => rot^[k] (p t)) (fun t => h t + Fin.ofNat 4 k) := by
  induction k with
  | zero =>
    have h0 : (Fin.ofNat 4 0 : Fin 4) = 0 := rfl
    simp only [Function.iterate_zero, id_eq, h0, add_zero]
    exact H
  | succ k ih =>
    have e1 : (fun t => rot^[k + 1] (p t)) = (fun t => rot (rot^[k] (p t))) := by
      funext t
      exact Function.iterate_succ_apply' rot k (p t)
    have e2 : (fun t => h t + Fin.ofNat 4 (k + 1)) = (fun t => (h t + Fin.ofNat 4 k) + 1) := by
      funext t
      rw [fin_ofNat_four_succ, add_assoc]
    rw [e1, e2, Function.iterate_succ_apply']
    exact ih.rotate

theorem hTurn_rotate_iter (h : ℤ → Fin 4) (k : ℕ) (t : ℤ) :
    hTurn (fun t => h t + Fin.ofNat 4 k) t = hTurn h t := by
  simp only [hTurn, add_right_comm (h t) (Fin.ofNat 4 k) 1, add_left_inj]

/-- Lemma 3: some quarter turn moves a non-zero shift into the quadrant `Q`. -/
theorem exists_rot_inQ {s : Cell} (hs : s ≠ 0) : ∃ k : ℕ, k < 4 ∧ InQ (rot^[k] s) := by
  obtain ⟨x, y⟩ := s
  have hxy : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hs rfl
  by_cases h0 : 0 ≤ x ∧ y < 0
  · exact ⟨0, by norm_num, by simpa [InQ, rot] using h0⟩
  by_cases h1 : x < 0 ∧ y ≤ 0
  · refine ⟨1, by norm_num, ?_⟩
    simp only [InQ, rot, Function.iterate_one]
    omega
  by_cases h2 : x ≤ 0 ∧ 0 < y
  · refine ⟨2, by norm_num, ?_⟩
    simp only [InQ, rot, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq]
    omega
  · refine ⟨3, by norm_num, ?_⟩
    simp only [InQ, rot, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq]
    omega

end AntHighway
