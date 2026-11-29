import AntHighway.Blank.Check
import AntHighway.RealAnt
import AntHighway.Rotate
import AntHighway.Record
import AntHighway.Converse
import AntHighway.Classic
import AntHighway.Statements

/-!
# The classic ant on the blank grid enters the classic highway at step 9977

`rl_blank_classic : BlankEntersClassic` (the statement and `blank` are in `Statements.lean`):
started on the blank grid at `(0,0)` heading up, the classic ant is on a highway of period 104
and shift `(-2,2)`; from step 9977 on it reads the classic word from its first letter (place
`(t - 9977) mod 104` at step `t`); and from no earlier step on does it read the classic word,
started at any place (the letters at steps 9976 and 10080 differ).

The road:

* `BlankSim` (`Blank/Sim.lean`): a fast simulator (colours mod 2 as the bits of one natural
  number) that represents `run` at every step; `Blank/Check.lean`: the kernel runs it.
* `isHighway_pB`: the highway of the first known normal word (`Converse`), turned by a half turn
  (`rotate_iter 2`), started at time 43 of its period (`shift_time`) and moved to `(-15,-10)`
  (`translate`), where the simulator finds the ant at step 9977, heading left.
* `follow`: a real ant that starts on a highway, reads its letters for `N` steps, and then only
  meets cells of even colour that the highway never visited before time 0, follows it for ever.
  The letters come from the kernel's run; the rest from the height `y` (it grows by 2 per
  period): from time 2141 on the highway has `y ≥ 31`, so its cells sit on bits `≥ 3461`,
  above every odd colour at step 9977; before time 0 it has `y ≤ -4`.
-/

namespace AntHighway

namespace BlankAux

open BlankSim

/-! ## The simulator on the blank run -/

theorem rel_blank (t : ℕ) : Rel (run RL blank t) (bitRun s0 t) := rel_run rel_s0 t

theorem turnAt_blank (t : ℕ) : turnAt RL blank t = bitLetter (bitRun s0 t) :=
  turnR_of_rel (rel_blank t)

/-! ## Following a highway from a start state that agrees with it -/

/-- A real ant that starts where a highway is at time 0, reads the highway's letters for `N`
steps, and from then on stands only on cells of even start colour that the highway did not visit
before time 0, follows the highway for ever. -/
theorem follow {P : ℕ} {s : Cell} {p : ℤ → Cell} {h : ℤ → Fin 4}
    (H : IsHighway RL P s p h) (σ : State) (N : ℕ)
    (hpos : σ.pos = p 0) (hhead : σ.head = h 0)
    (hlet : ∀ n : ℕ, n < N → turnAt RL σ n = hTurn h n)
    (hcol : ∀ n : ℕ, N ≤ n → σ.grid (p n) % 2 = 0)
    (hback : ∀ n : ℕ, N ≤ n → ∀ t' : ℤ, t' < 0 → p t' ≠ p n) :
    ∀ n : ℕ, (run RL σ n).pos = p n ∧ (run RL σ n).head = h n := by
  refine H.run_follow hpos hhead (fun n hf => ?_)
  by_cases hn : n < N
  · exact (hlet n hn).trans (H.hTurn_eq_turnR n)
  · -- an even start colour, plus the visits since time 0, which are all the visits
    have hn' : N ≤ n := not_lt.mp hn
    have h0 := hcol n hn'
    rw [grid_follow hf, ← visits_nat_eq_of_neg (hback n hn'), rl_turnR, rl_turnR]
    have hm : (σ.grid (p n) + visits p n) % 2 = visits p n % 2 := by omega
    rw [hm]

/-! ## The classic highway, placed where the blank run meets it -/

/-- The bits `e` of the first known normal word. -/
abbrev eK : ℕ → Bool := fun m => knownE1.getD m false
/-- The bits `u` of the first known normal word. -/
abbrev uK : ℕ → Bool := fun m => knownU1.getD m false

/-- The highway of the first known normal word: shift `(2,-2)`, at `(0,0)` heading up at 0. -/
def p0 : ℤ → Cell := Converse.pathOf (wq eK uK) 104 (2, -2)
/-- The headings of `p0`. -/
def h0 : ℤ → Fin 4 := Converse.headOf eK uK 104

/-- `p0` is that highway, and it turns by the word. -/
theorem isHighway_p0 : IsHighway RL 104 (2, -2) p0 h0 ∧
    ∀ t : ℤ, hTurn h0 t = wtau eK uK (t % ((104 : ℕ) : ℤ)).toNat := by
  obtain ⟨H, -, -, ht⟩ := Converse.isHighway_pathOf (ρ := RL) (P := 104) (s := (2, -2))
    (by decide) (by decide) known_normal
  exact ⟨H, ht⟩

/-- `p0` turned by a half turn, started at time 43 of its period, moved to `(-15,-10)`. -/
def pB (t : ℤ) : Cell := (rot^[2] (p0 (t + 43)) - rot^[2] (p0 43)) + (-15, -10)
/-- The headings of `pB`: those of `h0` from time 43 on, turned by a half turn. -/
def hB (t : ℤ) : Fin 4 := h0 (t + 43) + Fin.ofNat 4 2

/-- `pB` is a highway of period 104 and shift `(-2,2)` (`rot^[2] (2,-2)` computes to `(-2,2)`). -/
theorem isHighway_pB : IsHighway RL 104 (-2, 2) pB hB :=
  ((isHighway_p0.1.rotate_iter 2).shift_time 43).translate (-15, -10)

theorem hTurn_hB (t : ℤ) : hTurn hB t = wtau eK uK ((t + 43) % ((104 : ℕ) : ℤ)).toNat :=
  (hTurn_rot_shift h0 2 43 t).trans (isHighway_p0.2 (t + 43))

/-- The first known word, read as a turn word, is the classic word from place 61. -/
theorem wtau_known : ∀ r : ℕ, r < 104 →
    wtau eK uK r = classicWord.getD ((r + 61) % 104) false := by
  decide +kernel

/-- At time `n ≥ 0` the placed highway reads the classic word at place `n mod 104`. -/
theorem hTurn_hB_nat (n : ℕ) : hTurn hB n = classicWord.getD (n % 104) false := by
  rw [hTurn_hB, wtau_known _ (by omega)]
  congr 1
  omega

/-! ## The height of the placed highway -/

theorem p0_snd (t : ℤ) :
    (p0 t).2 = (wq eK uK (t % ((104 : ℕ) : ℤ)).toNat).2 - 2 * (t / ((104 : ℕ) : ℤ)) := by
  simp only [p0, Converse.pathOf, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  ring

theorem p0_43 : (p0 43).2 = 5 := by decide +kernel

theorem wq_y : ∀ r : ℕ, r < 104 → -1 ≤ (wq eK uK r).2 ∧ (wq eK uK r).2 ≤ 6 := by
  decide +kernel

theorem pB_snd (t : ℤ) : (pB t).2 = -(p0 (t + 43)).2 + (p0 43).2 - 10 := by
  simp only [pB, rot_iterate_two, Prod.snd_add, Prod.snd_sub, Prod.snd_neg]
  ring

/-- From time 2141 on, the placed highway is at height `y ≥ 31`. -/
theorem pB_snd_far {n : ℕ} (hn : 2141 ≤ n) : 31 ≤ (pB n).2 := by
  rw [pB_snd, p0_snd, p0_43]
  have hr : (((n : ℤ) + 43) % ((104 : ℕ) : ℤ)).toNat < 104 := by omega
  have h1 := (wq_y _ hr).2
  have hk : 21 ≤ ((n : ℤ) + 43) / ((104 : ℕ) : ℤ) := by omega
  omega

/-- Before time 0, the placed highway is at height `y ≤ -4`. -/
theorem pB_snd_neg {t : ℤ} (ht : t < 0) : (pB t).2 ≤ -4 := by
  rw [pB_snd, p0_snd, p0_43]
  have hr : ((t + 43) % ((104 : ℕ) : ℤ)).toNat < 104 := by omega
  have h1 := (wq_y _ hr).1
  have hk : (t + 43) / ((104 : ℕ) : ℤ) ≤ 0 := by omega
  omega

/-! ## Cells below `y = 31` are on high bits -/

theorem sq_le_pair (a b : ℕ) : b * b ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h <;> nlinarith

theorem zig_natCast (n : ℕ) : zig (n : ℤ) = 2 * n := rfl

theorem enc_ge {z : Cell} (hz : 31 ≤ z.2) : 3461 ≤ enc z := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ z.2)
  have h2 : 62 ≤ zig z.2 := by rw [hm, zig_natCast]; omega
  have h3 := sq_le_pair (zig z.1) (zig z.2)
  unfold enc
  nlinarith

/-- From time 2141 on, the placed highway meets only cells of even colour at step 9977. -/
theorem colour_far {n : ℕ} (hn : 2141 ≤ n) : (run RL blank 9977).grid (pB n) % 2 = 0 := by
  have hg := (rel_blank 9977).2.2 (pB n)
  have hb : (bitRun s0 9977).g < 2 ^ 3461 := kernel_check.2.2.2.1
  have hpow : 2 ^ 3461 ≤ 2 ^ enc (pB n) :=
    pow_le_pow_right₀ (by norm_num) (enc_ge (pB_snd_far hn))
  have hlt : (bitRun s0 9977).g < 2 ^ enc (pB n) := lt_of_lt_of_le hb hpow
  rw [Nat.testBit_lt_two_pow hlt] at hg
  rcases Nat.mod_two_eq_zero_or_one ((run RL blank 9977).grid (pB n)) with h | h
  · exact h
  · rw [h] at hg
    simp at hg

end BlankAux

open BlankSim BlankAux in
/-- The classic ant on the blank grid enters the classic highway at step 9977
(`BlankEntersClassic`). -/
theorem rl_blank_classic : BlankEntersClassic := by
  obtain ⟨k1, k2, k3, -, k5⟩ := kernel_check
  have hR := rel_blank 9977
  have hF := follow isHighway_pB (run RL blank 9977) 2141
    (by
      rw [hR.1, k2]
      change _ = (rot^[2] (p0 (0 + 43)) - rot^[2] (p0 43)) + (-15, -10)
      rw [zero_add, sub_self, zero_add])
    (by
      rw [hR.2.1, k3]
      decide +kernel)
    (fun n hn => by
      rw [turnAt_add, turnAt_blank, bitRun_add, checkFrom_spec 2141 _ 0 k5 n hn, hTurn_hB_nat,
        Nat.zero_add])
    (fun n hn => colour_far hn)
    (fun n hn t' ht' he => by
      have h1 := pB_snd_far hn
      have h2 := pB_snd_neg ht'
      rw [he] at h2
      omega)
  obtain ⟨hE, hT⟩ :=
    RealAnt.eventually_of_highway isHighway_pB 9977 (fun n => by rw [run_add]; exact hF n)
  -- from step 9977 on, the letter of step `9977 + n` is the classic letter at place `n mod 104`
  have hturn (n : ℕ) : turnAt RL blank (9977 + n) = classicWord.getD (n % 104) false := by
    rw [hT n, hTurn_hB_nat]
  refine ⟨hE, fun t ht => ?_, fun t₁ j h => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [hturn n, Nat.add_sub_cancel_left]
  · -- the letters at steps 9976 (L) and 10080 (R) differ, so no period starts before 9977
    by_contra hlt
    have h1 := h 9976 (by omega)
    have h2 := h 10080 (by omega)
    rw [show (10080 + j) % 104 = (9976 + j) % 104 by omega, ← h1, turnAt_blank 9976, k1,
      show (10080 : ℕ) = 9977 + 103 from rfl, hturn 103] at h2
    revert h2
    decide

end AntHighway
