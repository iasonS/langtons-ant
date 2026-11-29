import AntHighway.Encode

/-!
# Generic clause lemmas for the soundness of `encode`

Each lemma says: an assignment that gives the one-hot variables of a walk (or of a colour row)
their meaning satisfies every clause of that generic family.

Everything lives in the namespace `AntHighway.EncSound`.
-/

namespace AntHighway

namespace EncSound

open Enc

/-- The clause `C` has a true literal under `asg`. -/
def ClauseSat (asg : ℕ → Bool) (C : Clause) : Prop := ∃ l ∈ C, litTrue asg l = true

theorem clauseSat_of_mem {asg : ℕ → Bool} {C : Clause} {l : ℤ} (hl : l ∈ C)
    (h : litTrue asg l = true) : ClauseSat asg C := ⟨l, hl, h⟩

theorem clauseSat_of_any {asg : ℕ → Bool} {C : Clause} (h : C.any (litTrue asg) = true) :
    ClauseSat asg C := List.any_eq_true.mp h

/-- Walk clauses (C3) of one coordinate: `w` is the walk, `b` its move bits, `d` the change when
the bit is true; the one-hot variables `W m a` mean `a = w m` on the range `R m`. -/
theorem walkClauses_sat {P : ℕ} {R : ℕ → ℤ → Bool} {W : ℕ → ℤ → ℕ} {bit : ℕ → ℕ} {d : ℤ}
    (asg : ℕ → Bool) (w : ℕ → ℤ) (b : ℕ → Bool)
    (hstep : ∀ m, m < P / 2 → w (m + 1) = w m + if b m then d else -d)
    (hrange : ∀ m, m ≤ P / 2 → R m (w m) = true)
    (hW : ∀ m a, R m a = true → asg (W m a) = decide (a = w m))
    (hWpos : ∀ m a, 0 < W m a)
    (hbit : ∀ m, m < P / 2 → asg (bit m) = b m)
    (hbitpos : ∀ m, 0 < bit m) :
    ∀ C ∈ walkClauses P R W bit d, ClauseSat asg C := by
  intro C hC
  obtain ⟨m, hm, hC | hC⟩ := mem_walkClauses.mp hC
  · obtain ⟨a, ha, hC | hC⟩ := mem_walkFwd.mp hC
    · have hRa : R m a = true := (List.mem_filter.mp ha).2
      by_cases hwa : a = w m
      · cases hb : b m
        · refine clauseSat_of_mem (l := nlit (bit m)) ?_ ?_
          · split_ifs at hC <;> simp [hC]
          · rw [litTrue_nlit, hbit m hm, hb]; rfl
        · have h1 : w (m + 1) = a + d := by rw [hstep m hm, hb, hwa]; rfl
          have h2 : R (m + 1) (a + d) = true := h1 ▸ hrange (m + 1) (by omega)
          rw [ite_eq_left h2] at hC
          refine clauseSat_of_mem (l := plit (W (m + 1) (a + d))) (by simp [hC]) ?_
          rw [litTrue_plit _ (hWpos _ _), hW _ _ h2, h1]
          simp
      · refine clauseSat_of_mem (l := nlit (W m a)) ?_ ?_
        · split_ifs at hC <;> simp [hC]
        · rw [litTrue_nlit, hW m a hRa]
          simp [hwa]
    · have hRa : R m a = true := (List.mem_filter.mp ha).2
      by_cases hwa : a = w m
      · cases hb : b m
        · have h1 : w (m + 1) = a - d := by rw [hstep m hm, hb, hwa]; simp [sub_eq_add_neg]
          have h2 : R (m + 1) (a - d) = true := h1 ▸ hrange (m + 1) (by omega)
          rw [ite_eq_left h2] at hC
          refine clauseSat_of_mem (l := plit (W (m + 1) (a - d))) (by simp [hC]) ?_
          rw [litTrue_plit _ (hWpos _ _), hW _ _ h2, h1]
          simp
        · refine clauseSat_of_mem (l := plit (bit m)) ?_ ?_
          · split_ifs at hC <;> simp [hC]
          · rw [litTrue_plit _ (hbitpos m), hbit m hm, hb]
      · refine clauseSat_of_mem (l := nlit (W m a)) ?_ ?_
        · split_ifs at hC <;> simp [hC]
        · rw [litTrue_nlit, hW m a hRa]
          simp [hwa]
  · obtain ⟨a, ha, hC | hC⟩ := mem_walkBwd.mp hC
    · have hRa : R (m + 1) a = true := (List.mem_filter.mp ha).2
      by_cases hwa : a = w (m + 1)
      · cases hb : b m
        · refine clauseSat_of_mem (l := nlit (bit m)) ?_ ?_
          · split_ifs at hC <;> simp [hC]
          · rw [litTrue_nlit, hbit m hm, hb]; rfl
        · have h1 : w m = a - d := by
            have := hstep m hm
            rw [hb, ← hwa] at this
            simp only [ite_true] at this
            omega
          have h2 : R m (a - d) = true := h1 ▸ hrange m (by omega)
          rw [ite_eq_left h2] at hC
          refine clauseSat_of_mem (l := plit (W m (a - d))) (by simp [hC]) ?_
          rw [litTrue_plit _ (hWpos _ _), hW _ _ h2, h1]
          simp
      · refine clauseSat_of_mem (l := nlit (W (m + 1) a)) ?_ ?_
        · split_ifs at hC <;> simp [hC]
        · rw [litTrue_nlit, hW (m + 1) a hRa]
          simp [hwa]
    · have hRa : R (m + 1) a = true := (List.mem_filter.mp ha).2
      by_cases hwa : a = w (m + 1)
      · cases hb : b m
        · have h1 : w m = a + d := by
            have := hstep m hm
            rw [hb, ← hwa] at this
            simp only [Bool.false_eq_true, ite_false] at this
            omega
          have h2 : R m (a + d) = true := h1 ▸ hrange m (by omega)
          rw [ite_eq_left h2] at hC
          refine clauseSat_of_mem (l := plit (W m (a + d))) (by simp [hC]) ?_
          rw [litTrue_plit _ (hWpos _ _), hW _ _ h2, h1]
          simp
        · refine clauseSat_of_mem (l := plit (bit m)) ?_ ?_
          · split_ifs at hC <;> simp [hC]
          · rw [litTrue_plit _ (hbitpos m), hbit m hm, hb]
      · refine clauseSat_of_mem (l := nlit (W (m + 1) a)) ?_ ?_
        · split_ifs at hC <;> simp [hC]
        · rw [litTrue_nlit, hW (m + 1) a hRa]
          simp [hwa]

/-- Row clauses of one coordinate: exactly one `W m a` of each row is true. -/
theorem rowClauses_sat {P : ℕ} {R : ℕ → ℤ → Bool} {W : ℕ → ℤ → ℕ}
    (asg : ℕ → Bool) (w : ℕ → ℤ)
    (hR : ∀ m a, R m a = true → -((P / 2 : ℕ) : ℤ) ≤ a ∧ a ≤ ((P / 2 : ℕ) : ℤ))
    (hrange : ∀ m, m ≤ P / 2 → R m (w m) = true)
    (hW : ∀ m a, R m a = true → asg (W m a) = decide (a = w m))
    (hWpos : ∀ m a, 0 < W m a) :
    ∀ C ∈ rowClauses P R W, ClauseSat asg C := by
  intro C hC
  obtain ⟨m, hm, hC | ⟨a, a', ha, ha', hlt, -, hC⟩⟩ := mem_rowClauses.mp hC
  · refine clauseSat_of_mem (l := plit (W m (w m))) ?_ ?_
    · rw [hC]
      exact List.mem_map.mpr ⟨w m, (mem_row hR).mpr (hrange m hm), rfl⟩
    · rw [litTrue_plit _ (hWpos _ _), hW _ _ (hrange m hm)]
      simp
  · have hRa := (mem_row hR).mp ha
    by_cases hwa : a = w m
    · refine clauseSat_of_mem (l := nlit (W m a')) (by simp [hC]) ?_
      rw [litTrue_nlit, hW _ _ ha']
      have : a' ≠ w m := by omega
      simp [this]
    · refine clauseSat_of_mem (l := nlit (W m a)) (by simp [hC]) ?_
      rw [litTrue_nlit, hW _ _ hRa]
      simp [hwa]

/-- `exactlyOne n g` under an assignment where `g k` means `k = c`, with `c < n`. -/
theorem exactlyOne_sat {n : ℕ} {g : ℕ → ℕ} (asg : ℕ → Bool) (c : ℕ) (hc : c < n)
    (hg : ∀ k, k < n → asg (g k) = decide (k = c)) (hgpos : ∀ k, 0 < g k) :
    ∀ C ∈ exactlyOne n g, ClauseSat asg C := by
  intro C hC
  rcases mem_exactlyOne.mp hC with hC | ⟨i, j, hij, hj, hC⟩
  · refine clauseSat_of_mem (l := plit (g c)) ?_ ?_
    · rw [hC]
      exact List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩
    · rw [litTrue_plit _ (hgpos c), hg c hc]
      simp
  · by_cases hic : i = c
    · refine clauseSat_of_mem (l := nlit (g j)) (by simp [hC]) ?_
      rw [litTrue_nlit, hg j hj]
      have : j ≠ c := by omega
      simp [this]
    · refine clauseSat_of_mem (l := nlit (g i)) (by simp [hC]) ?_
      rw [litTrue_nlit, hg i (by omega)]
      simp [hic]

end EncSound

end AntHighway
