import AntHighway.Rotate
import AntHighway.Record
import AntHighway.NormalForm
import AntHighway.Converse
import AntHighway.EncodeSound
import AntHighway.RealAnt
import AntHighway.Classic
import AntHighway.Cert
import AntHighway.Statements

/-!
# The main theorems

`CertFacts` (in `Cert.lean`) is what the verified checker cake_lpr establishes: every SAT
problem of the case list, as printed by `lake exe emit`, has no solution. Lean proves
everything else.

* `rl_no_highway_below_104 : CertFacts → NoHighwayBelow104`: the classic ant, started on any
  finite picture, never settles into a highway with a period below 104.
* `rl_highway_104_is_classic : CertFacts → Highway104IsClassic`: one with period 104 is the
  classic highway: from some step on the ant reads the classic word, started at some place.
* `rl_classic_exists : ClassicExists`: the classic highway exists (no SAT needed).

The three Props are stated in `Statements.lean`.

The road (helpers in `MainAux`): the real ant gives an abstract highway (`RealAnt`); a quarter
turn puts its shift in `Q` (`Rotate`); a time shift puts a height record at time 0 with the ant
at `(0,0)` (`Record`); its normal word (`NormalForm`) satisfies the CNF of its case
(`EncodeSound`), which `CertFacts` forbids, except at `(104, (2,-2))` for the two known words.
-/

namespace AntHighway

namespace MainAux

/-- The road of `rl_no_highway_below_104` up to the normal word: a real ant on a finite
picture that settles into a highway gives, after a quarter turn of the plane and a time shift
to a height record, a normal word of one of the cases, whose turns are the real turns from
some step on. -/
theorem normal_road {σ : State} (hσ : FinitePicture σ) {P : ℕ} {s : Cell}
    (hH : EventuallyHighway RL σ P s) :
    ∃ (s' : Cell) (e u : ℕ → Bool) (tr : ℤ) (t₀ : ℕ),
      0 < P ∧ Even P ∧ s' ∈ shifts P ∧ IsNormalWord RL P s' e u ∧
      ∀ t : ℕ, t₀ ≤ t → turnAt RL σ t = wtau e u (((t : ℤ) - tr) % (P : ℤ)).toNat := by
  obtain ⟨p, h, H, t₀, hagree⟩ := highway_of_eventually hσ hH
  obtain ⟨k, -, hQ⟩ := exists_rot_inQ H.s_ne
  have H1 := H.rotate_iter k
  obtain ⟨tr, hrec⟩ := H1.exists_record hQ.2
  have H2 := H1.shift_time tr
  obtain ⟨hs, hw, hturn⟩ := H2.normalWord hQ (by simp only [zero_add, sub_self]) (by
    intro t' ht'
    have := hrec (t' + tr) (by omega)
    simp only [Prod.snd_sub]
    linarith)
  refine ⟨rot^[k] s, _, _, tr, t₀, H.P_pos, H.even_P, hs, hw, fun t ht => ?_⟩
  have h3 := hturn ((t : ℤ) - tr)
  rw [hTurn_rot_shift h k tr, sub_add_cancel] at h3
  rw [RealAnt.turnAt_eq_hTurn (fun t ht => (hagree t ht).2) ht, h3]

/-- Every even period below 104, with a shift of its normal form, is one of the cases. -/
theorem mem_casesBelow104 {P : ℕ} {s : Cell} (hP : 0 < P) (hPe : Even P) (hlt : P < 104)
    (hs : s ∈ shifts P) : (P, s) ∈ casesBelow104 := by
  unfold casesBelow104
  rw [List.mem_flatMap]
  refine ⟨P, ?_, ?_⟩
  · unfold periodsBelow104
    rw [List.mem_map]
    obtain ⟨r, hr⟩ := hPe
    refine ⟨r - 1, ?_, ?_⟩
    · rw [List.mem_range]
      omega
    · omega
  · rw [List.mem_map]
    exact ⟨s, hs, rfl⟩

/-- At a time `r < 104`, the turn of a word reads only bits below 52. -/
theorem wtau_congr {e u e' u' : ℕ → Bool} {r : ℕ}
    (hag : ∀ m, m < 104 / 2 → e m = e' m ∧ u m = u' m) (hr : r < 104) :
    wtau e u r = wtau e' u' r := by
  unfold wtau
  have h1 := hag (r / 2) (by omega)
  have h2 := hag (r / 2 - 1) (by omega)
  rw [h1.1, h1.2, h2.2]

end MainAux

/-- No highway below period 104 (`NoHighwayBelow104`), given what cake_lpr checks. -/
theorem rl_no_highway_below_104 (hc : CertFacts) : NoHighwayBelow104 := by
  intro σ hσ P s hH
  obtain ⟨s', e, u, tr, t₀, hP, hPe, hs, hw, -⟩ := MainAux.normal_road hσ hH
  by_contra hge
  have hlt : P < 104 := not_le.mp hge
  apply hc.1 (P, s') (MainAux.mem_casesBelow104 hP hPe hlt hs)
  change Satisfiable (certCNF P s')
  have hsat := encode_satisfiable hP hPe hs hw [] (fun k hk => by cases hk)
  have hno : ¬ (P = 104 ∧ s' = (2, -2)) := fun h' => absurd h'.1 (by omega)
  rw [certCNF, ite_eq_right hno]
  exact hsat

/-- A highway of period 104 is the classic highway (`Highway104IsClassic`), given what cake_lpr
checks. -/
theorem rl_highway_104_is_classic (hc : CertFacts) : Highway104IsClassic := by
  intro σ hσ s hH
  obtain ⟨s', e, u, tr, t₀, hP, hPe, hs, hw, hturn⟩ := MainAux.normal_road hσ hH
  have hk : ∃ k ∈ knownWords, ∀ m, m < 104 / 2 →
      e m = k.1.getD m false ∧ u m = k.2.getD m false := by
    by_contra hno
    have hdiff : ∀ k ∈ knownWords, ∃ m, m < 104 / 2 ∧
        (e m ≠ k.1.getD m false ∨ u m ≠ k.2.getD m false) := by
      intro k hk
      by_contra h1
      apply hno
      refine ⟨k, hk, fun m hm => ?_⟩
      by_contra h2
      exact h1 ⟨m, hm, not_and_or.mp h2⟩
    apply hc.2 s' hs
    by_cases hs2 : s' = (2, -2)
    · subst hs2
      have hsat := encode_satisfiable hP hPe hs hw knownWords hdiff
      have hyes : (104 = 104 ∧ ((2, -2) : Cell) = (2, -2)) := ⟨rfl, rfl⟩
      rw [certCNF, ite_eq_left hyes]
      exact hsat
    · have hsat := encode_satisfiable hP hPe hs hw [] (fun k hk => by cases hk)
      have hno : ¬ (104 = 104 ∧ s' = (2, -2)) := fun h' => hs2 h'.2
      rw [certCNF, ite_eq_right hno]
      exact hsat
  obtain ⟨k, hkmem, hag⟩ := hk
  obtain ⟨j, hj⟩ := known_tau k hkmem
  refine ⟨t₀, (((j : ℤ) - tr) % 104).toNat, fun t ht => ?_⟩
  have hlt : (((t : ℤ) - tr) % ((104 : ℕ) : ℤ)).toNat < 104 := by omega
  rw [hturn t ht, MainAux.wtau_congr hag hlt, hj _ hlt]
  congr 1
  omega

/-- The classic highway exists (`ClassicExists`); no SAT problem is needed. -/
theorem rl_classic_exists : ClassicExists := by
  obtain ⟨p, h, H, -, -, hturn⟩ := highway_of_normalWord (by decide) (by decide) known_normal
  obtain ⟨σ, hσ, hrun⟩ := run_of_highway H
  obtain ⟨hE, hT⟩ := RealAnt.eventually_of_highway H 0 (fun n => by rw [zero_add]; exact hrun n)
  obtain ⟨j, hj⟩ := known_tau (knownE1, knownU1) List.mem_cons_self
  refine ⟨σ, hσ, hE, j, fun t => ?_⟩
  have h1 := hturn (t : ℤ)
  rw [show ((t : ℤ) % ((104 : ℕ) : ℤ)).toNat = t % 104 by omega] at h1
  rw [show (t + j) % 104 = (t % 104 + j) % 104 by omega, ← hj (t % 104) (Nat.mod_lt _ (by decide)),
    ← h1, ← hT t, zero_add]

/-- All of it in one statement. `CertFacts` is what cake_lpr checks, file by file. -/
theorem main_theorem :
    (CertFacts → NoHighwayBelow104 ∧ Highway104IsClassic) ∧ ClassicExists :=
  ⟨fun hc => ⟨rl_no_highway_below_104 hc, rl_highway_104_is_classic hc⟩, rl_classic_exists⟩

end AntHighway
