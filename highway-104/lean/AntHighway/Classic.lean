import AntHighway.Known

/-!
# Facts about the classic word and the two known normal words (proved by computation)

Every fact about the words is checked by the kernel (`decide +kernel`); `rl_turnR`, the rule RL
read on even and odd colours, is a short `simp`. The only check that needs care is
(N3): read literally, the start picture `wB` is a sum over 104 shifts of a count over the
period, for each of the 104 times. `ClassicCheck.wB_diag` rewrites it, for the shift `(2,-2)`,
as one count over the period (a cell `q r'` lies `j` shifts ahead of `z` for at most one `j`),
and the kernel checks that form.
-/

namespace AntHighway

/-- Sanity check: `classicWord` has 104 letters, so `classicWord.getD (i % 104) false` never
falls back to its default `false`. -/
theorem classicWord_length : classicWord.length = 104 := by
  decide +kernel

/-- Sanity check: `classicWord` is the 104-letter string of `Known.lean`'s header, with
`R` = `true` and `L` = `false`. -/
theorem classicWord_eq_string : classicWord =
    "LRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLL\
      LRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRLLR".toList.map (· == 'R') := by
  decide +kernel

/-- The classic rule turns R on an even colour and L on an odd one. -/
theorem rl_turnR (c : ℕ) : RL.turnR c = decide (c % 2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [Rule.turnR, Rule.n, RL, h]

/-- Sanity check: the two known words are one highway. Read as turn words, the second is the
first started 10 steps later (time 10 is the first word's next height record: `y = -1` there,
`y ≥ 0` before). -/
theorem known_tau_shift : ∀ r : ℕ, r < 104 →
    wtau (fun m => knownE2.getD m false) (fun m => knownU2.getD m false) r =
      wtau (fun m => knownE1.getD m false) (fun m => knownU1.getD m false) ((r + 10) % 104) := by
  decide +kernel

/-- Each known word, read as a turn word, is `classicWord` started at some place. -/
theorem known_tau : ∀ k ∈ knownWords, ∃ j : ℕ, ∀ r : ℕ, r < 104 →
    wtau (fun m => k.1.getD m false) (fun m => k.2.getD m false) r =
      classicWord.getD ((r + j) % 104) false := by
  intro k hk
  simp only [knownWords, List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl
  · exact ⟨61, by decide +kernel⟩
  · exact ⟨71, by decide +kernel⟩

namespace ClassicCheck

/-- `d = j • (2,-2)` for some `j` with `1 ≤ j ≤ 104`. -/
def DiagHit (d : Cell) : Prop := d.1 + d.2 = 0 ∧ d.1 % 2 = 0 ∧ 2 ≤ d.1 ∧ d.1 ≤ 208

instance : DecidablePred DiagHit := fun d => by unfold DiagHit; infer_instance

/-- At most one `j` hits, and one does exactly when `DiagHit (w - z)`. -/
theorem sum_diag (w z : Cell) :
    (∑ j ∈ Finset.Icc 1 104, if w = z + ((j : ℕ) : ℤ) • ((2, -2) : Cell) then 1 else 0) =
      if DiagHit (w - z) then 1 else 0 := by
  have key : ∀ j : ℕ, (w = z + ((j : ℕ) : ℤ) • ((2, -2) : Cell)) ↔
      (w.1 - z.1 = 2 * (j : ℤ) ∧ w.2 - z.2 = -2 * (j : ℤ)) := by
    intro j
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    omega
  have hD : DiagHit (w - z) ↔ (w.1 - z.1) + (w.2 - z.2) = 0 ∧ (w.1 - z.1) % 2 = 0 ∧
      2 ≤ w.1 - z.1 ∧ w.1 - z.1 ≤ 208 := by
    simp only [DiagHit, Prod.fst_sub, Prod.snd_sub]
  by_cases hd : DiagHit (w - z)
  · rw [ite_eq_left hd]
    rw [hD] at hd
    rw [Finset.sum_eq_single ((w.1 - z.1) / 2).toNat]
    · rw [ite_eq_left]
      rw [key]
      omega
    · intro j _ hne
      rw [ite_eq_right]
      rw [key]
      omega
    · intro hn
      exfalso
      apply hn
      rw [Finset.mem_Icc]
      omega
  · rw [ite_eq_right hd]
    rw [hD] at hd
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [ite_eq_right]
    rw [key]
    omega

/-- The start picture at shift `(2,-2)` and period 104, as one count over the period. -/
theorem wB_diag (e u : ℕ → Bool) (z : Cell) :
    wB e u 104 (2, -2) z = ∑ r ∈ Finset.range 104, if DiagHit (wq e u r - z) then 1 else 0 := by
  unfold wB wF
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  exact sum_diag (wq e u r) z

/-- (N3) for the first known word, in the form of `wB_diag`, checked by the kernel. -/
theorem known_N3_fast : ∀ r : ℕ, r < 104 →
    wtau (fun m => knownE1.getD m false) (fun m => knownU1.getD m false) r =
      RL.turnR ((∑ r' ∈ Finset.range 104,
          if DiagHit (wq (fun m => knownE1.getD m false) (fun m => knownU1.getD m false) r' -
            wq (fun m => knownE1.getD m false) (fun m => knownU1.getD m false) r) then 1 else 0) +
        ((Finset.range r).filter (fun r' =>
          wq (fun m => knownE1.getD m false) (fun m => knownU1.getD m false) r' =
            wq (fun m => knownE1.getD m false) (fun m => knownU1.getD m false) r)).card) := by
  decide +kernel

end ClassicCheck

/-- The first known word is a normal word (so the classic highway exists). -/
theorem known_normal :
    IsNormalWord RL 104 (2, -2) (fun m => knownE1.getD m false)
      (fun m => knownU1.getD m false) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro r hr
  rw [wcol, ClassicCheck.wB_diag]
  exact ClassicCheck.known_N3_fast r hr

end AntHighway
