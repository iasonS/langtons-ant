import AntHighway.EncodeSound.Word
import AntHighway.EncodeSound.Generic

/-!
# Every clause family of `encode` holds under the assignment a normal word induces

The assignment is `Enc.wordAssign ρ P s e u` (header of `Encode.lean`). One lemma per family
(PROOF.md section 7, "Conversely"), then all of `encode`, then the blocking clauses.

Everything lives in the namespace `AntHighway.EncSound`.
-/

namespace AntHighway

namespace EncSound

open Enc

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

section Families

variable {ρ : Rule} {P : ℕ} {s : Cell} {e u : ℕ → Bool}

/-- (C1) `u (M-1)`. -/
theorem famC1_sat (hP : 0 < P) (hP2 : P % 2 = 0) (hw : IsNormalWord ρ P s e u) :
    ∀ C ∈ famC1 P, ClauseSat (wordAssign ρ P s e u) C := by
  intro C hC
  simp only [famC1, List.mem_singleton] at hC
  subst hC
  refine clauseSat_of_mem (l := plit (varU P (P / 2 - 1))) (by simp) ?_
  rw [litTrue_plit _ (varU_pos _ _), wordAssign_varU (by omega), hw.N1u]

/-- (C2) the turn bits. -/
theorem famC2_sat (hP2 : P % 2 = 0) :
    ∀ C ∈ famC2 P, ClauseSat (wordAssign ρ P s e u) C := by
  intro C hC
  obtain ⟨m, hm, hC | hC⟩ := mem_famC2.mp hC
  · have hE : wordAssign ρ P s e u (varE P m) = e m := wordAssign_varE hm
    unfold turnEven at hC
    split_ifs at hC with h0
    · subst h0
      have hT : wordAssign ρ P s e u (varT P 0) = e 0 := by
        rw [wordAssign_varT (by omega)]
        simp [wtau]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl <;>
      · apply clauseSat_of_any
        simp only [List.any_cons, List.any_nil, Bool.or_false, litTrue_nlit,
          litTrue_plit _ (varE_pos _ _), litTrue_plit _ (varT_pos _ _), hE, hT]
        cases e 0 <;> rfl
    · have hU : wordAssign ρ P s e u (varU P (m - 1)) = u (m - 1) := wordAssign_varU (by omega)
      have hT : wordAssign ρ P s e u (varT P (2 * m)) = (u (m - 1) == e m) := by
        rw [wordAssign_varT (by omega)]
        have h1 : 2 * m / 2 = m := by omega
        simp [wtau, h1, h0]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl | rfl <;>
      · apply clauseSat_of_any
        simp only [List.any_cons, List.any_nil, Bool.or_false, litTrue_nlit,
          litTrue_plit _ (varU_pos _ _), litTrue_plit _ (varE_pos _ _),
          litTrue_plit _ (varT_pos _ _), hU, hE, hT]
        cases u (m - 1) <;> cases e m <;> rfl
  · have hE : wordAssign ρ P s e u (varE P m) = e m := wordAssign_varE hm
    have hU : wordAssign ρ P s e u (varU P m) = u m := wordAssign_varU hm
    have hT : wordAssign ρ P s e u (varT P (2 * m + 1)) = (e m != u m) := by
      rw [wordAssign_varT (by omega)]
      have h1 : (2 * m + 1) / 2 = m := by omega
      have h2 : (2 * m + 1) % 2 = 1 := by omega
      simp [wtau, h1, h2]
    unfold turnOdd at hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl | rfl <;>
    · apply clauseSat_of_any
      simp only [List.any_cons, List.any_nil, Bool.or_false, litTrue_nlit,
        litTrue_plit _ (varU_pos _ _), litTrue_plit _ (varE_pos _ _),
        litTrue_plit _ (varT_pos _ _), hU, hE, hT]
      cases u m <;> cases e m <;> rfl

/-- (C3) the walk starts at `(0, 0)`. -/
theorem famC3start_sat :
    ∀ C ∈ famC3start P, ClauseSat (wordAssign ρ P s e u) C := by
  intro C hC
  simp only [famC3start, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · refine clauseSat_of_mem (l := plit (varX P 0 0)) (by simp) ?_
    rw [litTrue_plit _ (varX_pos _ _ _), wordAssign_varX (Nat.zero_le _) (by omega) (by omega)]
    simp [walkX]
  · refine clauseSat_of_mem (l := plit (varY P 0 0)) (by simp) ?_
    rw [litTrue_plit _ (varY_pos _ _ _), wordAssign_varY (Nat.zero_le _) (by omega) (by omega)]
    simp [walkY]

theorem varX_meaning {m : ℕ} {a : ℤ} (h : inXR P s m a = true) :
    wordAssign ρ P s e u (varX P m a) = decide (a = walkX e m) := by
  have := inXR_bound h
  exact wordAssign_varX this.1 (by omega) (by omega)

theorem varY_meaning {m : ℕ} {b : ℤ} (h : inYR P s m b = true) :
    wordAssign ρ P s e u (varY P m b) = decide (b = walkY u m) := by
  have := inYR_bound h
  exact wordAssign_varY this.1 (by omega) (by omega)

/-- (C3) the x walk. -/
theorem famWalkX_sat (hw : IsNormalWord ρ P s e u) :
    ∀ C ∈ famWalkX P s, ClauseSat (wordAssign ρ P s e u) C :=
  walkClauses_sat (wordAssign ρ P s e u) (walkX e) e (fun m _ => walkX_succ e m)
    (fun _ hm => walkX_inXR hw hm) (fun _ _ h => varX_meaning h) (varX_pos P)
    (fun _ hm => wordAssign_varE hm) (varE_pos P)

/-- (C3) the y walk. -/
theorem famWalkY_sat (hw : IsNormalWord ρ P s e u) :
    ∀ C ∈ famWalkY P s, ClauseSat (wordAssign ρ P s e u) C :=
  walkClauses_sat (wordAssign ρ P s e u) (walkY u) u
    (fun m _ => by rw [walkY_succ]; cases u m <;> simp)
    (fun _ hm => walkY_inYR hw hm) (fun _ _ h => varY_meaning h) (varY_pos P)
    (fun _ hm => wordAssign_varU hm) (varU_pos P)

/-- Row clauses of x. -/
theorem famRowsX_sat (hw : IsNormalWord ρ P s e u) :
    ∀ C ∈ famRowsX P s, ClauseSat (wordAssign ρ P s e u) C :=
  rowClauses_sat (wordAssign ρ P s e u) (walkX e) inXR_box (fun _ hm => walkX_inXR hw hm)
    (fun _ _ h => varX_meaning h) (varX_pos P)

/-- Row clauses of y. -/
theorem famRowsY_sat (hw : IsNormalWord ρ P s e u) :
    ∀ C ∈ famRowsY P s, ClauseSat (wordAssign ρ P s e u) C :=
  rowClauses_sat (wordAssign ρ P s e u) (walkY u) inYR_box (fun _ hm => walkY_inYR hw hm)
    (fun _ _ h => varY_meaning h) (varY_pos P)

/-- The colour variables of a cell of a region, at a slot `≤ P`. -/
theorem varG_meaning {r : ℕ} {z : Cell} (hreg : inReg P s r z = true) {slot k : ℕ}
    (hslot : slot ≤ P) (hk : k < ρ.n) :
    wordAssign ρ P s e u (varG P ρ.n z slot k) =
      decide (k = (wB e u P s z + ((Finset.range slot).filter (fun r' => wq e u r' = z)).card)
        % ρ.n) := by
  have hb := inReg_box hreg
  exact wordAssign_varG hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hslot hk

/-- (C4) the start rows. -/
theorem famC4start_sat :
    ∀ C ∈ famC4start ρ P s, ClauseSat (wordAssign ρ P s e u) C := by
  intro C hC
  obtain ⟨z, hz, hC⟩ := mem_famC4start.mp hC
  obtain ⟨r, -, hreg⟩ := inCells_iff.mp hz
  exact exactlyOne_sat (wordAssign ρ P s e u) _ (Nat.mod_lt _ (rule_n_pos ρ))
    (fun k hk => varG_meaning hreg (Nat.zero_le _) hk) (varG_pos P ρ.n z 0) C hC

/-- (C4) the rows after each visitable time. -/
theorem famC4visit_sat :
    ∀ C ∈ famC4visit ρ P s, ClauseSat (wordAssign ρ P s e u) C := by
  intro C hC
  obtain ⟨⟨r, z⟩, ⟨hr, hreg⟩, hC⟩ := mem_famC4visit.mp hC
  exact exactlyOne_sat (wordAssign ρ P s e u) _ (Nat.mod_lt _ (rule_n_pos ρ))
    (fun k hk => varG_meaning hreg (by simp only at hr ⊢; omega) hk) (varG_pos P ρ.n z (r + 1)) C hC

/-- (C5) the visit clauses. -/
theorem famC5_sat (hP2 : P % 2 = 0) (hw : IsNormalWord ρ P s e u) :
    ∀ C ∈ famC5 ρ P s, ClauseSat (wordAssign ρ P s e u) C := by
  intro C hC
  obtain ⟨⟨r, z⟩, ⟨hr, hreg⟩, hC⟩ := mem_famC5.mp hC
  simp only at hr hreg hC
  obtain ⟨k, hk, hC⟩ := mem_visitClauses.mp hC
  have hn := rule_n_pos ρ
  obtain ⟨hx, hy⟩ := inReg_iff.mp hreg
  have hXv : wordAssign ρ P s e u (varX P (r / 2 + r % 2) z.1) =
      decide (z.1 = walkX e (r / 2 + r % 2)) := varX_meaning hx
  have hYv : wordAssign ρ P s e u (varY P (r / 2) z.2) = decide (z.2 = walkY u (r / 2)) :=
    varY_meaning hy
  have hTv : wordAssign ρ P s e u (varT P r) = wtau e u r := wordAssign_varT hr
  have hg0 : ∀ k, k < ρ.n → wordAssign ρ P s e u (varG P ρ.n z (prevSlot P s z r) k) =
      decide (k = (wB e u P s z + ((Finset.range r).filter (fun r' => wq e u r' = z)).card)
        % ρ.n) := by
    intro k hk
    rw [varG_meaning hreg (le_trans (prevSlot_le z r) hr.le) hk, filter_prevSlot hw hP2 z hr.le]
  have hg1 : ∀ k, k < ρ.n → wordAssign ρ P s e u (varG P ρ.n z (r + 1) k) =
      decide (k = (wB e u P s z + ((Finset.range r).filter (fun r' => wq e u r' = z)).card +
        if wq e u r = z then 1 else 0) % ρ.n) := by
    intro k hk
    rw [varG_meaning hreg (by omega) hk, card_filter_range_succ, add_assoc]
  have hhere : wq e u r = z ↔ (z.1 = walkX e (r / 2 + r % 2) ∧ z.2 = walkY u (r / 2)) := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      exact Prod.ext h1.symm h2.symm
  generalize hc0 : wB e u P s z + ((Finset.range r).filter (fun r' => wq e u r' = z)).card = c0
    at hg0 hg1
  -- when the ant is not at `z` at time `r`, one of `x`, `y` is false
  have hnot : wq e u r ≠ z → ∀ L : List ℤ, ClauseSat (wordAssign ρ P s e u)
      (nlit (varX P (r / 2 + r % 2) z.1) :: nlit (varY P (r / 2) z.2) :: L) := by
    intro hq L
    by_cases hx1 : z.1 = walkX e (r / 2 + r % 2)
    · have hy1 : z.2 ≠ walkY u (r / 2) := fun h => hq (hhere.mpr ⟨hx1, h⟩)
      refine clauseSat_of_mem (l := nlit (varY P (r / 2) z.2)) (by simp) ?_
      rw [litTrue_nlit, hYv]
      simp [hy1]
    · refine clauseSat_of_mem (l := nlit (varX P (r / 2 + r % 2) z.1)) (by simp) ?_
      rw [litTrue_nlit, hXv]
      simp [hx1]
  rcases hC with hC | hC | hC | hC
  · subst hC
    by_cases hq : wq e u r = z
    · by_cases hkc : k = c0 % ρ.n
      · refine clauseSat_of_mem (l := plit (varG P ρ.n z (r + 1) ((k + 1) % ρ.n))) (by simp) ?_
        rw [litTrue_plit _ (varG_pos _ _ _ _ _), hg1 _ (Nat.mod_lt _ hn), ite_eq_left hq, hkc]
        simp [Nat.add_mod]
      · refine clauseSat_of_mem (l := nlit (varG P ρ.n z (prevSlot P s z r) k)) (by simp) ?_
        rw [litTrue_nlit, hg0 k hk]
        simp [hkc]
    · exact hnot hq _
  · subst hC
    by_cases hx1 : z.1 = walkX e (r / 2 + r % 2)
    · refine clauseSat_of_mem (l := plit (varX P (r / 2 + r % 2) z.1)) (by simp) ?_
      rw [litTrue_plit _ (varX_pos _ _ _), hXv]
      simp [hx1]
    · have hq : wq e u r ≠ z := fun h => hx1 (hhere.mp h).1
      by_cases hkc : k = c0 % ρ.n
      · refine clauseSat_of_mem (l := plit (varG P ρ.n z (r + 1) k)) (by simp) ?_
        rw [litTrue_plit _ (varG_pos _ _ _ _ _), hg1 k hk, ite_eq_right hq, add_zero]
        simp [hkc]
      · refine clauseSat_of_mem (l := nlit (varG P ρ.n z (prevSlot P s z r) k)) (by simp) ?_
        rw [litTrue_nlit, hg0 k hk]
        simp [hkc]
  · subst hC
    by_cases hy1 : z.2 = walkY u (r / 2)
    · refine clauseSat_of_mem (l := plit (varY P (r / 2) z.2)) (by simp) ?_
      rw [litTrue_plit _ (varY_pos _ _ _), hYv]
      simp [hy1]
    · have hq : wq e u r ≠ z := fun h => hy1 (hhere.mp h).2
      by_cases hkc : k = c0 % ρ.n
      · refine clauseSat_of_mem (l := plit (varG P ρ.n z (r + 1) k)) (by simp) ?_
        rw [litTrue_plit _ (varG_pos _ _ _ _ _), hg1 k hk, ite_eq_right hq, add_zero]
        simp [hkc]
      · refine clauseSat_of_mem (l := nlit (varG P ρ.n z (prevSlot P s z r) k)) (by simp) ?_
        rw [litTrue_nlit, hg0 k hk]
        simp [hkc]
  · subst hC
    by_cases hq : wq e u r = z
    · by_cases hkc : k = c0 % ρ.n
      · have hcol : c0 = wcol e u P s r := by
          rw [← hc0, wcol, hq]
        have hturn : ρ.turnR k = wtau e u r := by
          rw [hkc, turnR_mod, hcol, hw.N3 r hr]
        refine clauseSat_of_mem
          (l := if ρ.turnR k = true then plit (varT P r) else nlit (varT P r)) (by simp) ?_
        split_ifs with htk
        · rw [litTrue_plit _ (varT_pos _ _), hTv, ← hturn, htk]
        · rw [litTrue_nlit, hTv, ← hturn]
          simp [htk]
      · refine clauseSat_of_mem (l := nlit (varG P ρ.n z (prevSlot P s z r) k)) (by simp) ?_
        rw [litTrue_nlit, hg0 k hk]
        simp [hkc]
    · exact hnot hq _

/-- (C6) the start picture. -/
theorem famC6_sat (hP2 : P % 2 = 0) (hs : s ∈ shifts P) (hw : IsNormalWord ρ P s e u) :
    ∀ C ∈ famC6 ρ P s, ClauseSat (wordAssign ρ P s e u) C := by
  intro C hC
  obtain ⟨z, hz, hC⟩ := mem_famC6.mp hC
  have hn := rule_n_pos ρ
  obtain ⟨r0, -, hreg0⟩ := inCells_iff.mp hz
  have hg0 : ∀ k, k < ρ.n →
      wordAssign ρ P s e u (varG P ρ.n z 0 k) = decide (k = wB e u P s z % ρ.n) := by
    intro k hk
    rw [varG_meaning hreg0 (Nat.zero_le _) hk]
    simp
  cases hj : nextJ P s z with
  | none =>
    rw [hj, Option.map_none] at hC
    have hB := wB_of_nextJ_none hw hP2 hj
    rcases mem_startClauses_none.mp hC with hC | ⟨k, hk1, hk, hC⟩
    · subst hC
      refine clauseSat_of_mem (l := plit (varG P ρ.n z 0 0)) (by simp) ?_
      rw [litTrue_plit _ (varG_pos _ _ _ _ _), hg0 0 hn, hB]
      simp
    · subst hC
      refine clauseSat_of_mem (l := nlit (varG P ρ.n z 0 k)) (by simp) ?_
      rw [litTrue_nlit, hg0 k hk, hB]
      have : k ≠ 0 := by omega
      simp [this]
  | some j =>
    rw [hj, Option.map_some] at hC
    obtain ⟨-, -, hwc, -⟩ := nextJ_some hj
    obtain ⟨r1, -, hreg1⟩ := inCells_iff.mp hwc
    have hf : ∀ k, k < ρ.n →
        wordAssign ρ P s e u (varG P ρ.n (z + (j : ℤ) • s) (lastSlot P s (z + (j : ℤ) • s)) k) =
          decide (k = wB e u P s z % ρ.n) := by
      intro k hk
      rw [varG_meaning hreg1 (lastSlot_le _) hk, card_filter_lastSlot hw hP2,
        wB_of_nextJ_some hw hP2 hs hz hj, add_comm]
    obtain ⟨k, hk, hC | hC⟩ := mem_startClauses_some.mp hC
    · subst hC
      by_cases hkc : k = wB e u P s z % ρ.n
      · refine clauseSat_of_mem
          (l := plit (varG P ρ.n (z + (j : ℤ) • s) (lastSlot P s (z + (j : ℤ) • s)) k))
          (by simp) ?_
        rw [litTrue_plit _ (varG_pos _ _ _ _ _), hf k hk]
        simp [hkc]
      · refine clauseSat_of_mem (l := nlit (varG P ρ.n z 0 k)) (by simp) ?_
        rw [litTrue_nlit, hg0 k hk]
        simp [hkc]
    · subst hC
      by_cases hkc : k = wB e u P s z % ρ.n
      · refine clauseSat_of_mem (l := plit (varG P ρ.n z 0 k)) (by simp) ?_
        rw [litTrue_plit _ (varG_pos _ _ _ _ _), hg0 k hk]
        simp [hkc]
      · refine clauseSat_of_mem
          (l := nlit (varG P ρ.n (z + (j : ℤ) • s) (lastSlot P s (z + (j : ℤ) • s)) k))
          (by simp) ?_
        rw [litTrue_nlit, hf k hk]
        simp [hkc]

/-- Every clause of `encode` holds under the induced assignment. -/
theorem encode_clauses_sat (hP : 0 < P) (hP2 : P % 2 = 0) (hs : s ∈ shifts P)
    (hw : IsNormalWord ρ P s e u) :
    ∀ C ∈ encode ρ P s, ClauseSat (wordAssign ρ P s e u) C := by
  intro C hC
  rcases mem_encode.mp hC with h | h | h | h | h | h | h | h | h | h | h
  · exact famC1_sat hP hP2 hw C h
  · exact famC2_sat hP2 C h
  · exact famC3start_sat C h
  · exact famWalkX_sat hw C h
  · exact famRowsX_sat hw C h
  · exact famWalkY_sat hw C h
  · exact famRowsY_sat hw C h
  · exact famC4start_sat C h
  · exact famC4visit_sat C h
  · exact famC5_sat hP2 hw C h
  · exact famC6_sat hP2 hs hw C h

/-- A blocking clause of a word that differs from `(e, u)` at some `m < M` holds. -/
theorem blockClause_sat {eb ub : List Bool} {m : ℕ} (hm : m < P / 2)
    (hd : e m ≠ eb.getD m false ∨ u m ≠ ub.getD m false) :
    ClauseSat (wordAssign ρ P s e u) (blockClause P eb ub) := by
  rcases hd with hd | hd
  · refine clauseSat_of_mem
      (l := if eb.getD m false then -((varE P m : ℕ) : ℤ) else ((varE P m : ℕ) : ℤ)) ?_ ?_
    · unfold blockClause
      exact List.mem_append_left _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)
    · cases hb : eb.getD m false
      · rw [hb] at hd
        simp only [Bool.false_eq_true, ite_false]
        rw [show ((varE P m : ℕ) : ℤ) = plit (varE P m) from rfl, litTrue_plit _ (varE_pos _ _),
          wordAssign_varE hm]
        simpa using hd
      · rw [hb] at hd
        simp only [ite_true]
        rw [show -((varE P m : ℕ) : ℤ) = nlit (varE P m) from rfl, litTrue_nlit,
          wordAssign_varE hm]
        simpa using hd
  · refine clauseSat_of_mem
      (l := if ub.getD m false then -((varU P m : ℕ) : ℤ) else ((varU P m : ℕ) : ℤ)) ?_ ?_
    · unfold blockClause
      exact List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)
    · cases hb : ub.getD m false
      · rw [hb] at hd
        simp only [Bool.false_eq_true, ite_false]
        rw [show ((varU P m : ℕ) : ℤ) = plit (varU P m) from rfl, litTrue_plit _ (varU_pos _ _),
          wordAssign_varU hm]
        simpa using hd
      · rw [hb] at hd
        simp only [ite_true]
        rw [show -((varU P m : ℕ) : ℤ) = nlit (varU P m) from rfl, litTrue_nlit,
          wordAssign_varU hm]
        simpa using hd

end Families

end EncSound

end AntHighway
