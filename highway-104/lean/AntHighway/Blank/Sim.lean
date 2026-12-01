import AntHighway.Defs
import AntHighway.Known

/-!
# A fast simulator of the classic ant, checked against `run`

`run` keeps the grid as a chain of `Function.update` closures, far too slow to evaluate for
`10^4` steps in the kernel. `BitState` keeps only what the classic ant `RL` reads, the colours
mod 2, as the bits of one natural number `g`: bit `enc z` is the colour of `z` mod 2. A step
flips one bit (`g ^^^ 1 <<< i`) and reads one bit (`g.testBit i`); the kernel does both with GMP.
`Rel σ S` says that `S` represents the real state `σ`; it is kept by a step (`rel_step`).
-/

namespace AntHighway

namespace BlankSim

/-! ## Cells as bit indices -/

/-- An injection `ℤ → ℕ`. -/
def zig : ℤ → ℕ
  | Int.ofNat n => 2 * n
  | Int.negSucc n => 2 * n + 1

theorem zig_injective : Function.Injective zig := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;> simp only [zig] at h
  · rw [show a = b by omega]
  · omega
  · omega
  · rw [show a = b by omega]

/-- The bit index of a cell (an injection `Cell → ℕ`). -/
def enc (z : Cell) : ℕ := Nat.pair (zig z.1) (zig z.2)

theorem enc_injective : Function.Injective enc := by
  intro a b h
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h
  exact Prod.ext (zig_injective h1) (zig_injective h2)

/-! ## The simulator -/

/-- The colours mod 2 as the bits of `g`, the position, the heading. -/
structure BitState where
  /-- The colours mod 2: bit `enc z` is the colour of `z` mod 2. -/
  g : ℕ
  /-- The cell the ant stands on. -/
  pos : Cell
  /-- The way the ant faces. -/
  head : Fin 4

/-- The letter read: R (`true`) on an even colour. -/
def bitLetter (S : BitState) : Bool := !S.g.testBit (enc S.pos)

/-- One step: flip the bit under the ant, turn by the letter read, move one cell forward. -/
def bitStep (S : BitState) : BitState :=
  { g := S.g ^^^ (1 <<< enc S.pos)
    pos := S.pos + dir (turnHead (bitLetter S) S.head)
    head := turnHead (bitLetter S) S.head }

/-- The simulator state after `n` steps. -/
def bitRun (S : BitState) : ℕ → BitState
  | 0 => S
  | n + 1 => bitStep (bitRun S n)

/-- The blank grid, the ant at `(0,0)` heading up. -/
def s0 : BitState := ⟨0, (0, 0), 0⟩

theorem bitRun_succ' (S : BitState) : ∀ n : ℕ, bitRun S (n + 1) = bitRun (bitStep S) n
  | 0 => rfl
  | n + 1 => by
    change bitStep (bitRun S (n + 1)) = bitStep (bitRun (bitStep S) n)
    rw [bitRun_succ' S n]

theorem bitRun_add (S : BitState) (a : ℕ) : ∀ b : ℕ, bitRun S (a + b) = bitRun (bitRun S a) b
  | 0 => rfl
  | b + 1 => by
    change bitStep (bitRun S (a + b)) = bitStep (bitRun (bitRun S a) b)
    rw [bitRun_add S a b]

/-! ## The simulator represents the real ant -/

/-- `S` represents `σ`: same position, same heading, and bit `enc z` of `S.g` is the colour of
`z` mod 2. -/
def Rel (σ : State) (S : BitState) : Prop :=
  σ.pos = S.pos ∧ σ.head = S.head ∧ ∀ z, S.g.testBit (enc z) = decide (σ.grid z % 2 = 1)

theorem turnR_RL (c : ℕ) : RL.turnR c = !decide (c % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;>
    simp [Rule.turnR, Rule.n, RL, h]

/-- Under `Rel`, the simulator reads the real letter. -/
theorem turnR_of_rel {σ : State} {S : BitState} (hr : Rel σ S) :
    RL.turnR (σ.grid σ.pos) = bitLetter S := by
  obtain ⟨hp, -, hg⟩ := hr
  rw [turnR_RL, ← hg, hp]
  rfl

theorem rel_step {σ : State} {S : BitState} (hr : Rel σ S) : Rel (step RL σ) (bitStep S) := by
  have hb := turnR_of_rel hr
  obtain ⟨hp, hh, hg⟩ := hr
  refine ⟨?_, ?_, ?_⟩
  · change σ.pos + dir (turnHead (RL.turnR (σ.grid σ.pos)) σ.head) = _
    rw [hb, hp, hh]
    rfl
  · change turnHead (RL.turnR (σ.grid σ.pos)) σ.head = _
    rw [hb, hh]
    rfl
  · intro z
    change (S.g ^^^ (1 <<< enc S.pos)).testBit (enc z) =
      decide (Function.update σ.grid σ.pos (σ.grid σ.pos + 1) z % 2 = 1)
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, hg]
    by_cases hz : z = σ.pos
    · subst hz
      rw [Function.update_self, ← hp]
      rcases Nat.mod_two_eq_zero_or_one (σ.grid σ.pos) with h | h <;>
        simp [h, Nat.add_mod]
    · rw [Function.update_of_ne hz]
      have hne : enc S.pos ≠ enc z := fun he => hz (by rw [hp]; exact (enc_injective he).symm)
      simp [hne]

theorem rel_run {σ : State} {S : BitState} (hr : Rel σ S) : ∀ t : ℕ, Rel (run RL σ t) (bitRun S t)
  | 0 => hr
  | t + 1 => rel_step (rel_run hr t)

theorem rel_s0 : Rel ⟨fun _ => 0, (0, 0), 0⟩ s0 := by
  refine ⟨rfl, rfl, fun z => ?_⟩
  simp [s0]

/-! ## A checker: the letters read along a stretch of the run -/

/-- `checkFrom S i n`: for `m < n`, the letter read `m` steps after `S` is the classic letter
at place `i + m`. -/
def checkFrom (S : BitState) (i : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => (bitLetter S == classicWord.getD (i % 104) false) && checkFrom (bitStep S) (i + 1) n

theorem checkFrom_spec : ∀ (n : ℕ) (S : BitState) (i : ℕ), checkFrom S i n = true →
    ∀ m : ℕ, m < n → bitLetter (bitRun S m) = classicWord.getD ((i + m) % 104) false := by
  intro n
  induction n with
  | zero => intro S i _ m hm; omega
  | succ n ih =>
    intro S i hc m hm
    simp only [checkFrom, Bool.and_eq_true, beq_iff_eq] at hc
    rcases m with _ | m
    · exact hc.1
    · rw [bitRun_succ', ih (bitStep S) (i + 1) hc.2 m (by omega)]
      congr 2
      omega

end BlankSim

end AntHighway
