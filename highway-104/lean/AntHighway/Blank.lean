import AntHighway.Blank.Check
import AntHighway.RealAnt
import AntHighway.Rotate
import AntHighway.Record
import AntHighway.Converse
import AntHighway.Classic

/-!
# The classic ant on the blank grid enters the classic highway at step 9977

`rl_blank_classic`: started on the blank grid at `(0,0)` heading up, the classic ant is on a
highway of period 104 and shift `(-2,2)`; from step 9977 on it reads the classic word at place
`(t + 7) mod 104`; and 9977 is the first such step (the letters at 9976 and 10080 differ).

The road:

* `BlankSim` (`Blank/Sim.lean`): a fast simulator (colours mod 2 as the bits of one natural
  number) that represents `run` at every step; `Blank/Check.lean`: the kernel runs it.
* `HB`: the highway of the first known normal word (`Converse`), turned by a half turn
  (`rotate_iter 2`), started at time 43 of its period (`shift_time`) and moved to `(-15,-10)`,
  where the simulator finds the ant at step 9977, heading left.
* `follow`: a real ant that starts on a highway, reads its letters for `N` steps, and then only
  meets cells of even colour that the highway never visited before time 0, follows it for ever.
  The letters come from the kernel's run; the rest from the height `y` (it grows by 2 per
  period): from time 2141 on the highway has `y ≥ 31`, so its cells sit on bits `≥ 3461`,
  above every odd colour at step 9977; before time 0 it has `y ≤ -4`.
-/

namespace AntHighway

/-- The blank grid: every colour 0, the ant at `(0,0)` heading up. -/
def blank : State := { grid := fun _ => 0, pos := (0, 0), head := 0 }

namespace BlankAux

open BlankSim

/-! ## Runs in pieces, and the simulator on the blank run -/

theorem run_add (ρ : Rule) (σ : State) (a : ℕ) : ∀ b : ℕ, run ρ σ (a + b) = run ρ (run ρ σ a) b
  | 0 => rfl
  | b + 1 => by
    show step ρ (run ρ σ (a + b)) = step ρ (run ρ (run ρ σ a) b)
    rw [run_add ρ σ a b]

theorem turnAt_add (ρ : Rule) (σ : State) (a b : ℕ) :
    turnAt ρ (run ρ σ a) b = turnAt ρ σ (a + b) := by
  unfold turnAt
  rw [run_add]

theorem rel_blank (t : ℕ) : Rel (run RL blank t) (bitRun S0 t) := rel_run rel_S0 t

theorem turnAt_blank (t : ℕ) : turnAt RL blank t = bitLetter (bitRun S0 t) :=
  turnR_of_rel (rel_blank t)

/-! ## Following a highway from a start state that agrees with it -/

theorem visits_translate (p : ℤ → Cell) (c : Cell) (t : ℤ) :
    visits (fun t => p t + c) t = visits p t := by
  simp only [visits, add_left_inj]

/-- Moving the plane keeps a highway a highway. -/
theorem highway_translate {ρ : Rule} {P : ℕ} {s : Cell} {p : ℤ → Cell} {h : ℤ → Fin 4}
    (H : IsHighway ρ P s p h) (c : Cell) : IsHighway ρ P s (fun t => p t + c) h where
  P_pos := H.P_pos
  s_ne := H.s_ne
  per_pos t := by
    show p (t + P) + c = p t + c + s
    rw [H.per_pos t]
    abel
  per_head := H.per_head
  move t := by
    show p (t + 1) + c = p t + c + dir (h (t + 1))
    rw [H.move t]
    abel
  turn t := by
    rw [visits_translate]
    exact H.turn t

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
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact ⟨by rw [Nat.cast_zero]; exact hpos, by rw [Nat.cast_zero]; exact hhead⟩
    · obtain ⟨hp, hh⟩ := ih n (by omega)
      have hturn : RL.turnR ((run RL σ n).grid (run RL σ n).pos) = RL.turnR (visits p n) := by
        by_cases hn : n < N
        · exact (hlet n hn).trans (Converse.hTurn_of_turn (H.turn n))
        · have hn' : N ≤ n := not_lt.mp hn
          have hc : (run RL σ n).grid (run RL σ n).pos = σ.grid (p n) + visits p n := by
            rw [run_grid, hp]
            congr 1
            have hfilter : (Finset.range n).filter (fun t' => (run RL σ t').pos = p n) =
                (Finset.range n).filter (fun t' : ℕ => p (t' : ℤ) = p n) := by
              apply Finset.filter_congr
              intro t' ht'
              rw [(ih t' (by have := Finset.mem_range.mp ht'; omega)).1]
            rw [hfilter]
            unfold visits
            have hset : {t' : ℤ | t' < n ∧ p t' = p n} = (Nat.cast : ℕ → ℤ) ''
                ↑((Finset.range n).filter (fun t' : ℕ => p (t' : ℤ) = p n)) := by
              ext t'
              simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_range]
              constructor
              · rintro ⟨hlt, heq⟩
                by_cases h0 : t' < 0
                · exact absurd heq (hback n hn' t' h0)
                · refine ⟨t'.toNat, ⟨by omega, ?_⟩, by omega⟩
                  rw [Int.toNat_of_nonneg (by omega)]
                  exact heq
              · rintro ⟨m, ⟨hm, heq⟩, rfl⟩
                exact ⟨by exact_mod_cast hm, heq⟩
            rw [hset, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset]
          rw [hc, turnR_RL, turnR_RL]
          have h0 := hcol n hn'
          have hm : (σ.grid (p n) + visits p n) % 2 = visits p n % 2 := by omega
          rw [hm]
      have e : run RL σ (n + 1) = step RL (run RL σ n) := rfl
      rw [e]
      simp only [step]
      rw [hturn, hp, hh, ← H.turn n]
      push_cast
      exact ⟨(H.move n).symm, rfl⟩

/-! ## The classic highway, placed where the blank run meets it -/

abbrev eK : ℕ → Bool := fun m => knownE1.getD m false
abbrev uK : ℕ → Bool := fun m => knownU1.getD m false

/-- The highway of the first known normal word: shift `(2,-2)`, at `(0,0)` heading up at 0. -/
def p0 : ℤ → Cell := Converse.pathOf (wq eK uK) 104 (2, -2)
def h0 : ℤ → Fin 4 := Converse.headOf eK uK 104

theorem H0 : IsHighway RL 104 (2, -2) p0 h0 ∧
    ∀ t : ℤ, hTurn h0 t = wtau eK uK (t % ((104 : ℕ) : ℤ)).toNat := by
  obtain ⟨H, -, -, ht⟩ := Converse.isHighway_pathOf (ρ := RL) (P := 104) (s := (2, -2))
    (by decide) (by decide) known_normal
  exact ⟨H, ht⟩

/-- `p0` turned by a half turn, started at time 43 of its period, moved to `(-15,-10)`. -/
def pB (t : ℤ) : Cell := (rot^[2] (p0 (t + 43)) - rot^[2] (p0 43)) + (-15, -10)
def hB (t : ℤ) : Fin 4 := h0 (t + 43) + Fin.ofNat 4 2

theorem rot2_shift : rot^[2] ((2, -2) : Cell) = (-2, 2) := by decide

theorem HB : IsHighway RL 104 (-2, 2) pB hB := by
  have H1 := highway_translate ((H0.1.rotate_iter 2).shift_time 43) (-15, -10)
  rw [rot2_shift] at H1
  exact H1

theorem hTurn_hB (t : ℤ) : hTurn hB t = wtau eK uK ((t + 43) % ((104 : ℕ) : ℤ)).toNat := by
  have e1 := hTurn_shift_time (fun t => h0 t + Fin.ofNat 4 2) 43 t
  have e2 := hTurn_rotate_iter h0 2 (t + 43)
  exact e1.trans (e2.trans (H0.2 (t + 43)))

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

theorem rot2 (z : Cell) : rot^[2] z = -z := by
  obtain ⟨x, y⟩ := z
  rfl

theorem p0_snd (t : ℤ) :
    (p0 t).2 = (wq eK uK (t % ((104 : ℕ) : ℤ)).toNat).2 - 2 * (t / ((104 : ℕ) : ℤ)) := by
  simp only [p0, Converse.pathOf, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  ring

theorem p0_43 : (p0 43).2 = 5 := by decide +kernel

theorem wq_y : ∀ r : ℕ, r < 104 → -1 ≤ (wq eK uK r).2 ∧ (wq eK uK r).2 ≤ 6 := by
  decide +kernel

theorem pB_snd (t : ℤ) : (pB t).2 = -(p0 (t + 43)).2 + (p0 43).2 - 10 := by
  simp only [pB, rot2, Prod.snd_add, Prod.snd_sub, Prod.snd_neg]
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
  have hb : (bitRun S0 9977).g < 2 ^ 3461 := kernel_check.2.2.2.1
  have hpow : 2 ^ 3461 ≤ 2 ^ enc (pB n) :=
    pow_le_pow_right₀ (by norm_num) (enc_ge (pB_snd_far hn))
  have hlt : (bitRun S0 9977).g < 2 ^ enc (pB n) := lt_of_lt_of_le hb hpow
  rw [Nat.testBit_lt_two_pow hlt] at hg
  rcases Nat.mod_two_eq_zero_or_one ((run RL blank 9977).grid (pB n)) with h | h
  · exact h
  · rw [h] at hg
    simp at hg

end BlankAux

open BlankSim BlankAux in
/-- The classic ant on the blank grid: a highway of period 104 and shift `(-2,2)`; from step 9977
on it reads the classic word at place `(t + 7) mod 104`; and step 9976 does not fit the period. -/
theorem rl_blank_classic :
    EventuallyHighway RL blank 104 (-2, 2) ∧
    (∀ t : ℕ, 9977 ≤ t → turnAt RL blank t = classicWord.getD ((t + 7) % 104) false) ∧
    turnAt RL blank 9976 ≠ turnAt RL blank 10080 := by
  obtain ⟨k1, k2, k3, -, k5⟩ := kernel_check
  have hR := rel_blank 9977
  have hF := follow HB (run RL blank 9977) 2141
    (by
      rw [hR.1, k2]
      show _ = (rot^[2] (p0 (0 + 43)) - rot^[2] (p0 43)) + (-15, -10)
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
  have hrun : ∀ n : ℕ, (run RL blank (9977 + n)).pos = pB n ∧
      (run RL blank (9977 + n)).head = hB n := by
    intro n
    rw [run_add]
    exact hF n
  have hlet : ∀ n : ℕ, turnAt RL blank (9977 + n) = classicWord.getD (n % 104) false := by
    intro n
    rw [← turnAt_add, RealAnt.turnAt_eq_hTurn (t₀ := 0) (fun t _ => (hF t).2.symm)
      (Nat.zero_le n), hTurn_hB_nat]
  refine ⟨⟨by norm_num, by decide, 9977, fun t ht => ?_⟩, fun t ht => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show 9977 + n + 104 = 9977 + (n + 104) by ring, (hrun (n + 104)).1, (hrun (n + 104)).2,
      (hrun n).1, (hrun n).2]
    have hc : ((n + 104 : ℕ) : ℤ) = (n : ℤ) + ((104 : ℕ) : ℤ) := by push_cast; ring
    rw [hc]
    exact ⟨HB.per_pos n, HB.per_head n⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [hlet n, show (9977 + n + 7) % 104 = n % 104 by omega]
  · rw [turnAt_blank 9976, k1, show (10080 : ℕ) = 9977 + 103 from rfl, hlet 103]
    decide

end AntHighway
