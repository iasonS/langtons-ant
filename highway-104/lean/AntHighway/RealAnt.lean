import AntHighway.Basic

/-!
# From real ants to abstract highways and back (PROOF.md section 9)

First the helpers about runs: colours count visits (`run_grid`), runs in pieces (`run_add`),
visit counts at times `n ≥ 0` (`visits_nat_eq`), and a run that follows a highway step by step
(`IsHighway.run_follow`). Then the two directions: `highway_of_eventually` and
`run_of_highway`.
-/

namespace AntHighway

/-! ## Runs -/

/-- Colours count visits: a cell's colour is its start colour plus the number of earlier visits. -/
theorem run_grid (ρ : Rule) (σ : State) (t : ℕ) (z : Cell) :
    (run ρ σ t).grid z =
      σ.grid z + ((Finset.range t).filter (fun t' => (run ρ σ t').pos = z)).card := by
  induction t with
  | zero => simp only [run, Finset.range_zero, Finset.filter_empty, Finset.card_empty, add_zero]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    change (step ρ (run ρ σ n)).grid z = _
    simp only [step]
    by_cases hz : (run ρ σ n).pos = z
    · subst hz
      have hn : n ∉ (Finset.range n).filter (fun t' => (run ρ σ t').pos = (run ρ σ n).pos) :=
        fun hm => lt_irrefl n (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
      rw [ite_eq_left rfl, Finset.card_insert_of_notMem hn, Function.update_self, ih]
      ring
    · rw [ite_eq_right hz, Function.update_of_ne (Ne.symm hz), ih]

/-- The letter read at step `t` is R exactly when the heading turns clockwise. -/
theorem turnAt_eq (ρ : Rule) (σ : State) (t : ℕ) :
    turnAt ρ σ t = decide ((run ρ σ (t + 1)).head = (run ρ σ t).head + 1) := by
  have key : ∀ (r : Bool) (hd : Fin 4), r = decide (turnHead r hd = hd + 1) := by decide
  exact key (ρ.turnR ((run ρ σ t).grid (run ρ σ t).pos)) (run ρ σ t).head

/-- A run of `a + b` steps is a run of `b` steps from the state after `a` steps. -/
theorem run_add (ρ : Rule) (σ : State) (a : ℕ) : ∀ b : ℕ, run ρ σ (a + b) = run ρ (run ρ σ a) b
  | 0 => rfl
  | b + 1 => by
    change step ρ (run ρ σ (a + b)) = step ρ (run ρ (run ρ σ a) b)
    rw [run_add ρ σ a b]

/-- The letters read from the state after `a` steps are the letters read from step `a` on. -/
theorem turnAt_add (ρ : Rule) (σ : State) (a b : ℕ) :
    turnAt ρ (run ρ σ a) b = turnAt ρ σ (a + b) := by
  unfold turnAt
  rw [run_add]

/-- While a run has followed a path `p` (up to step `n`), the colour under the ant at step `n` is
its start colour plus the visits of the path since time 0. -/
theorem grid_follow {ρ : Rule} {σ : State} {p : ℤ → Cell} {n : ℕ}
    (hf : ∀ t ≤ n, (run ρ σ t).pos = p t) :
    (run ρ σ n).grid (run ρ σ n).pos =
      σ.grid (p n) + ((Finset.range n).filter (fun t : ℕ => p t = p n)).card := by
  have hfilter : (Finset.range n).filter (fun t => (run ρ σ t).pos = p n) =
      (Finset.range n).filter (fun t : ℕ => p t = p n) := by
    apply Finset.filter_congr
    intro t ht
    rw [hf t (Finset.mem_range.mp ht).le]
  rw [run_grid, hf n le_rfl, hfilter]

/-- The visits before a time `n ≥ 0`: those before time 0, plus a count over `range n`. -/
theorem visits_nat_eq {p : ℤ → Cell} {n : ℕ}
    (hfin : {t' : ℤ | t' < 0 ∧ p t' = p n}.Finite) :
    visits p n = Set.ncard {t' : ℤ | t' < 0 ∧ p t' = p n} +
      ((Finset.range n).filter (fun t : ℕ => p t = p n)).card := by
  unfold visits
  have hsplit : {t' : ℤ | t' < n ∧ p t' = p n} = {t' : ℤ | t' < 0 ∧ p t' = p n} ∪
      (Nat.cast : ℕ → ℤ) '' ↑((Finset.range n).filter (fun t : ℕ => p t = p n)) := by
    ext t'
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨hlt, heq⟩
      by_cases h0 : t' < 0
      · exact Or.inl ⟨h0, heq⟩
      · refine Or.inr ⟨t'.toNat, ⟨by omega, ?_⟩, by omega⟩
        rw [Int.toNat_of_nonneg (by omega)]
        exact heq
    · rintro (⟨h0, heq⟩ | ⟨m, ⟨hm, heq⟩, rfl⟩)
      · exact ⟨by omega, heq⟩
      · exact ⟨by exact_mod_cast hm, heq⟩
  have hdisj : Disjoint {t' : ℤ | t' < 0 ∧ p t' = p n}
      ((Nat.cast : ℕ → ℤ) '' ↑((Finset.range n).filter (fun t : ℕ => p t = p n))) := by
    rw [Set.disjoint_left]
    rintro t' ⟨h0, _⟩ ⟨m, _, rfl⟩
    omega
  rw [hsplit, Set.ncard_union_eq hdisj hfin ((Finset.finite_toSet _).image _),
    Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset]

/-- If no time before 0 visits the cell of a time `n ≥ 0`, its visit count is a count over
`range n`. -/
theorem visits_nat_eq_of_neg {p : ℤ → Cell} {n : ℕ} (hneg : ∀ t' : ℤ, t' < 0 → p t' ≠ p n) :
    visits p n = ((Finset.range n).filter (fun t : ℕ => p t = p n)).card := by
  have h0 : {t' : ℤ | t' < 0 ∧ p t' = p n} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun t' ht' => hneg t' ht'.1 ht'.2)
  rw [visits_nat_eq (by rw [h0]; exact Set.finite_empty), h0, Set.ncard_empty, zero_add]

/-- A run that starts where a highway is at time 0, and reads the highway's letter at every
step up to which it has followed the highway, follows it for ever. -/
theorem IsHighway.run_follow {ρ : Rule} {P : ℕ} {s : Cell} {p : ℤ → Cell} {h : ℤ → Fin 4}
    (H : IsHighway ρ P s p h) {σ : State} (hpos : σ.pos = p 0) (hhead : σ.head = h 0)
    (hread : ∀ n : ℕ, (∀ t ≤ n, (run ρ σ t).pos = p t) →
      ρ.turnR ((run ρ σ n).grid (run ρ σ n).pos) = ρ.turnR (visits p n)) :
    ∀ n : ℕ, (run ρ σ n).pos = p n ∧ (run ρ σ n).head = h n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact ⟨by rw [Nat.cast_zero]; exact hpos, by rw [Nat.cast_zero]; exact hhead⟩
    · obtain ⟨hp, hh⟩ := ih n (by omega)
      have hturn := hread n (fun t ht => (ih t (by omega)).1)
      have e : run ρ σ (n + 1) = step ρ (run ρ σ n) := rfl
      rw [e]
      simp only [step]
      rw [hturn, hp, hh, ← H.turn n]
      push_cast
      exact ⟨(H.move n).symm, rfl⟩

namespace RealAnt

/-! ## Helpers: the linear height `dotS s` and bounds that follow from periodicity alone -/

/-- The dot product with `s`: grows by `dotS s s > 0` per period along a path of shift `s`. -/
def dotS (s z : Cell) : ℤ := s.1 * z.1 + s.2 * z.2

/-- `dotS s` grows by `k * dotS s s` along `k • s`. -/
theorem dotS_add_smul (s z : Cell) (k : ℤ) : dotS s (z + k • s) = dotS s z + k * dotS s s := by
  simp only [dotS, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- `dotS s s > 0` for `s ≠ 0`. -/
theorem dotS_self_pos {s : Cell} (hs : s ≠ 0) : 0 < dotS s s := by
  obtain ⟨a, b⟩ := s
  simp only [dotS]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hs (by rw [hcon.1, hcon.2]; rfl)
  rcases hab with ha | hb
  · have := mul_self_pos.mpr ha
    nlinarith [mul_self_nonneg b]
  · have := mul_self_pos.mpr hb
    nlinarith [mul_self_nonneg a]

variable {P : ℕ} {s : Cell} {p : ℤ → Cell}

/-- Every time is a time of the first period plus a whole number of periods. -/
theorem decomp (hper : ∀ t : ℤ, p (t + P) = p t + s) (t : ℤ) :
    p t = p (t % P) + (t / P) • s := by
  conv_lhs => rw [← Int.emod_add_ediv_mul t P]
  exact per_mul hper _ _

/-- The height of the first period is bounded. -/
theorem bound_first_period (hP : 0 < P) (p : ℤ → Cell) (s : Cell) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ t : ℤ, |dotS s (p (t % P))| ≤ C := by
  refine ⟨∑ r ∈ Finset.range P, |dotS s (p r)|,
    Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun t => ?_⟩
  have h0 : 0 ≤ t % P := Int.emod_nonneg _ (by omega)
  have h1 : t % P < P := Int.emod_lt_of_pos _ (by omega)
  have e : (((t % P).toNat : ℕ) : ℤ) = t % P := Int.toNat_of_nonneg h0
  rw [← e]
  exact Finset.single_le_sum (f := fun r : ℕ => |dotS s (p r)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (by omega))

/-- Visit window from periodicity alone: repeat visits of a cell are boundedly far apart. -/
theorem window (hP : 0 < P) (hs : s ≠ 0) (hper : ∀ t : ℤ, p (t + P) = p t + s) :
    ∃ W : ℤ, ∀ t t' : ℤ, t' < t → p t' = p t → t - t' < W := by
  obtain ⟨C, hC0, hC⟩ := bound_first_period hP p s
  refine ⟨P * (2 * C + 1), fun t t' hlt heq => ?_⟩
  have e1 := congrArg (dotS s) (decomp hper t)
  have e2 := congrArg (dotS s) (decomp hper t')
  rw [dotS_add_smul] at e1 e2
  rw [heq] at e2
  have hS := dotS_self_pos hs
  have hq : t' / P ≤ t / P := Int.ediv_le_ediv (by omega) hlt.le
  have c1 := hC t
  have c2 := hC t'
  rw [abs_le] at c1 c2
  have key1 : (t / P - t' / P) * dotS s s ≤ 2 * C := by nlinarith
  have key2 : t / P - t' / P ≤ (t / P - t' / P) * dotS s s := by nlinarith
  have d1 := Int.emod_add_ediv_mul t P
  have d2 := Int.emod_add_ediv_mul t' P
  have m1 : t % P < P := Int.emod_lt_of_pos _ (by omega)
  have m2 : 0 ≤ t' % P := Int.emod_nonneg _ (by omega)
  have hP' : (0 : ℤ) < P := by exact_mod_cast hP
  nlinarith

/-- From periodicity alone: the path leaves every finite set for good. -/
theorem escape (hP : 0 < P) (hs : s ≠ 0) (hper : ∀ t : ℤ, p (t + P) = p t + s)
    {F : Set Cell} (hF : F.Finite) : ∃ T : ℤ, ∀ t : ℤ, T ≤ t → p t ∉ F := by
  obtain ⟨C, hC0, hC⟩ := bound_first_period hP p s
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ z ∈ F, dotS s z ≤ B := by
    obtain ⟨B, hB⟩ := (hF.image (dotS s)).bddAbove
    exact ⟨B, fun z hz => hB ⟨z, hz, rfl⟩⟩
  refine ⟨(|B| + C + 1) * P, fun t ht hmem => ?_⟩
  have e1 := congrArg (dotS s) (decomp hper t)
  rw [dotS_add_smul] at e1
  have hS := dotS_self_pos hs
  have hzB := hB _ hmem
  have c1 := hC t
  rw [abs_le] at c1
  have hk : |B| + C + 1 ≤ t / P := (Int.le_ediv_iff_mul_le (by omega)).mpr ht
  have hBabs := le_abs_self B
  have hk0 : 0 ≤ t / P := by have := abs_nonneg B; linarith
  have : t / P * 1 ≤ t / P * dotS s s := mul_le_mul_of_nonneg_left (by omega) hk0
  linarith

/-- A property that is invariant one period back and holds from some time on holds always. -/
theorem forall_of_eventually (hP : 0 < P) {Q : ℤ → Prop} (hQ : ∀ t, Q (t + P) → Q t)
    {T : ℤ} (hT : ∀ t, T ≤ t → Q t) : ∀ t, Q t := by
  intro t
  have key : ∀ k : ℕ, Q (t + k * P) → Q t := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero, zero_mul, add_zero]; exact id
    | succ k ih =>
      intro hk
      apply ih
      apply hQ
      convert hk using 1
      push_cast
      ring
  apply key (T - t).toNat
  apply hT
  have h1 : (0 : ℤ) ≤ (T - t).toNat := by positivity
  have h2 : T - t ≤ (T - t).toNat := Int.self_le_toNat (T - t)
  have hP' : (1 : ℤ) ≤ P := by exact_mod_cast hP
  nlinarith

/-- The two-sided periodic extension of a sequence that is periodic (up to the shift `s`). -/
theorem exists_perExt {α : Type*} [AddCommGroup α] {P : ℕ} (hP : 0 < P) (s : α) (f : ℕ → α)
    (hf : ∀ n, f (n + P) = f n + s) :
    ∃ F : ℤ → α, (∀ t : ℤ, F (t + P) = F t + s) ∧ ∀ n : ℕ, F n = f n := by
  have hmul : ∀ r k : ℕ, f (r + k * P) = f r + (k : ℤ) • s := by
    intro r k
    induction k with
    | zero => rw [zero_mul, add_zero, Nat.cast_zero, zero_smul, add_zero]
    | succ k ih =>
      rw [show r + (k + 1) * P = (r + k * P) + P by ring, hf, ih]
      push_cast
      rw [add_smul, one_smul, add_assoc]
  refine ⟨fun t => f (t % P).toNat + (t / P) • s, fun t => ?_, fun n => ?_⟩
  · have hP0 : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
    simp only
    rw [Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hP0, add_smul,
      one_smul, add_assoc]
  · simp only
    rw [← Int.natCast_mod, Int.toNat_natCast, ← Int.natCast_div]
    conv_rhs => rw [← Nat.mod_add_div' n P]
    rw [hmul]

/-- The same, for a sequence that is periodic from time `t₀` on. -/
theorem exists_perExt' {α : Type*} [AddCommGroup α] {P : ℕ} (hP : 0 < P) (s : α) (t₀ : ℕ)
    (f : ℕ → α) (hf : ∀ n, t₀ ≤ n → f (n + P) = f n + s) :
    ∃ F : ℤ → α, (∀ t : ℤ, F (t + P) = F t + s) ∧ ∀ n : ℕ, t₀ ≤ n → F n = f n := by
  obtain ⟨G, hGper, hGnat⟩ := exists_perExt hP s (fun n => f (t₀ + n))
    (fun n => by rw [← add_assoc]; exact hf _ (by omega))
  refine ⟨fun t => G (t - t₀), fun t => ?_, fun n hn => ?_⟩
  · simp only
    rw [show t + P - t₀ = (t - t₀) + P by ring]
    exact hGper _
  · simp only
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show ((t₀ + k : ℕ) : ℤ) - t₀ = (k : ℤ) by push_cast; ring]
    exact hGnat k

end RealAnt

/-- A real ant on a finite picture that settles into periodic motion with a non-zero shift
follows an abstract highway (on blank background) from some step on. -/
theorem highway_of_eventually {ρ : Rule} {σ : State} {P : ℕ} {s : Cell}
    (hσ : FinitePicture σ) (hH : EventuallyHighway ρ σ P s) :
    ∃ (p : ℤ → Cell) (h : ℤ → Fin 4), IsHighway ρ P s p h ∧
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → p t = (run ρ σ t).pos ∧ h t = (run ρ σ t).head := by
  classical
  obtain ⟨hP, hs, t₀, ht₀⟩ := hH
  obtain ⟨p, hper, hagree⟩ := RealAnt.exists_perExt' hP s t₀ (fun n => (run ρ σ n).pos)
    (fun n hn => (ht₀ n hn).1)
  obtain ⟨h, hperh, hagreeh⟩ := RealAnt.exists_perExt' hP (0 : Fin 4) t₀ (fun n => (run ρ σ n).head)
    (fun n hn => by rw [add_zero]; exact (ht₀ n hn).2)
  simp only [add_zero] at hperh
  -- the moves of the run, read on the extension
  have hstep : ∀ n : ℕ, t₀ ≤ n →
      p ((n : ℤ) + 1) = p n + dir (h ((n : ℤ) + 1)) ∧
      h ((n : ℤ) + 1) = turnHead (ρ.turnR ((run ρ σ n).grid (run ρ σ n).pos)) (h n) := by
    intro n hn
    have e1 := hagree (n + 1) (by omega)
    have e2 := hagreeh (n + 1) (by omega)
    push_cast at e1 e2
    rw [e1, e2, hagree n hn, hagreeh n hn]
    exact ⟨rfl, rfl⟩
  -- the old debris and the cells visited before `t₀`
  set F : Set Cell := {z | σ.grid z ≠ 0} ∪
    ↑((Finset.range t₀).image (fun t' => (run ρ σ t').pos)) with hF_def
  have hFfin : F.Finite := hσ.union (Finset.finite_toSet _)
  obtain ⟨TB, hTB⟩ := RealAnt.escape hP hs hper hFfin
  obtain ⟨W, hW⟩ := RealAnt.window hP hs hper
  have colour : ∀ t : ℕ, TB ≤ t → (t₀ : ℤ) + W ≤ t → t₀ ≤ t →
      (run ρ σ t).grid (run ρ σ t).pos = visits p t := by
    intro t h1 h2 h3
    have hz : (run ρ σ t).pos ∉ F := by rw [← hagree t h3]; exact hTB t h1
    have hgrid : σ.grid (run ρ σ t).pos = 0 := by
      by_contra hne
      exact hz (Or.inl hne)
    -- by the window, every earlier visit of the cell of `t` is at a time `≥ t₀`
    have hlate : ∀ t' : ℤ, t' < t → p t' = p t → (t₀ : ℤ) ≤ t' := fun t' hlt heq => by
      have := hW t t' hlt heq
      omega
    rw [run_grid, hgrid, zero_add, visits_nat_eq_of_neg (fun t' ht' heq => by
      have := hlate t' (by omega) heq
      omega)]
    congr 1
    apply Finset.filter_congr
    intro n hn
    by_cases hn0 : t₀ ≤ n
    · rw [← hagree n hn0, ← hagree t h3]
    · -- before `t₀` neither holds: the cell of `t` is not in `F`, and the window
      constructor
      · intro heq
        exact absurd (Or.inr (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), heq⟩))) hz
      · intro heq
        have := hlate n (by have := Finset.mem_range.mp hn; omega) heq
        omega
  refine ⟨p, h, ?_, t₀, fun t ht => ⟨hagree t ht, hagreeh t ht⟩⟩
  refine ⟨hP, hs, hper, hperh, ?_, ?_⟩
  · -- move
    refine RealAnt.forall_of_eventually hP (Q := fun t => p (t + 1) = p t + dir (h (t + 1)))
      (fun t ht => ?_) (T := t₀) (fun t ht => ?_)
    · rw [show t + P + 1 = (t + 1) + P by ring, hper, hper, hperh] at ht
      rw [add_right_comm] at ht
      exact add_right_cancel ht
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ t)
      exact (hstep n (by omega)).1
  · -- turn
    refine RealAnt.forall_of_eventually hP
      (Q := fun t => h (t + 1) = turnHead (ρ.turnR (visits p t)) (h t))
      (fun t ht => ?_) (T := max TB (max ((t₀ : ℤ) + W) t₀)) (fun t ht => ?_)
    · rwa [show t + P + 1 = (t + 1) + P by ring, hperh, hperh, visits_add_P hper] at ht
    · simp only [max_le_iff] at ht
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ t)
      rw [(hstep n (by omega)).2, colour n (by omega) (by omega) (by omega)]

/-- Every abstract highway is followed for ever by a real ant on a finite picture
(the seed of PROOF.md section 9). -/
theorem run_of_highway {ρ : Rule} {P : ℕ} {s : Cell} {p : ℤ → Cell} {h : ℤ → Fin 4}
    (H : IsHighway ρ P s p h) :
    ∃ σ : State, FinitePicture σ ∧ ∀ t : ℕ, (run ρ σ t).pos = p t ∧ (run ρ σ t).head = h t := by
  classical
  -- the seed: visits before time 0, on the cells the ant visits from time 0 on
  let g : Cell → ℕ := fun z =>
    if ∃ n : ℕ, p n = z then Set.ncard {t' : ℤ | t' < 0 ∧ p t' = z} else 0
  let σ : State := ⟨g, p 0, h 0⟩
  have hgrid : ∀ n : ℕ, σ.grid (p n) = Set.ncard {t' : ℤ | t' < 0 ∧ p t' = p n} := by
    intro n
    change g (p n) = _
    simp only [g]
    rw [ite_eq_left ⟨n, rfl⟩]
  -- the seed is finite: a cell visited before time 0 and again at `n ≥ 0` has `n < P * P`
  have hfin : FinitePicture σ := by
    apply (((Finset.range (P * P)).image (fun n : ℕ => p n)).finite_toSet).subset
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    change g z ≠ 0 at hz
    simp only [g] at hz
    by_cases hex : ∃ n : ℕ, p n = z
    · rw [ite_eq_left hex] at hz
      obtain ⟨n, rfl⟩ := hex
      obtain ⟨t', ht'0, ht'z⟩ := Set.nonempty_of_ncard_ne_zero hz
      have hwin : (n : ℤ) < (P : ℤ) * P := by have := H.visit_window ht'z; omega
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]
      exact ⟨n, by exact_mod_cast hwin, rfl⟩
    · rw [ite_eq_right hex] at hz
      exact absurd rfl hz
  -- before time 0 each cell is visited finitely often, by the window
  have hneg : ∀ n : ℕ, {t' : ℤ | t' < 0 ∧ p t' = p n}.Finite := fun n => by
    apply (Set.finite_Ico ((n : ℤ) - P * P) 0).subset
    rintro t' ⟨h0, heq⟩
    have := H.visit_window heq
    exact ⟨by omega, h0⟩
  refine ⟨σ, hfin, H.run_follow rfl rfl (fun n hf => ?_)⟩
  rw [grid_follow hf, hgrid, ← visits_nat_eq (hneg n)]

namespace RealAnt

/-- Where the run follows a path of headings, the letter read is the path's turn. -/
theorem turnAt_eq_hTurn {ρ : Rule} {σ : State} {h : ℤ → Fin 4} {t₀ : ℕ}
    (hh : ∀ t : ℕ, t₀ ≤ t → h t = (run ρ σ t).head) {t : ℕ} (ht : t₀ ≤ t) :
    turnAt ρ σ t = hTurn h t := by
  have e := hh (t + 1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at e
  rw [turnAt_eq, hTurn, e, hh t ht]

/-- A run that follows a highway from step `t₀` on is eventually on a highway of the same period
and shift, and from step `t₀` on reads the highway's turns. -/
theorem eventually_of_highway {ρ : Rule} {σ : State} {P : ℕ} {s : Cell} {p : ℤ → Cell}
    {h : ℤ → Fin 4} (H : IsHighway ρ P s p h) (t₀ : ℕ)
    (hrun : ∀ n : ℕ, (run ρ σ (t₀ + n)).pos = p n ∧ (run ρ σ (t₀ + n)).head = h n) :
    EventuallyHighway ρ σ P s ∧ ∀ n : ℕ, turnAt ρ σ (t₀ + n) = hTurn h n := by
  refine ⟨⟨H.P_pos, H.s_ne, t₀, fun t ht => ?_⟩, fun n => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [add_assoc, (hrun (n + P)).1, (hrun (n + P)).2, (hrun n).1, (hrun n).2, Nat.cast_add,
      H.per_pos, H.per_head]
    exact ⟨rfl, rfl⟩
  · rw [turnAt_eq, add_assoc, (hrun (n + 1)).2, (hrun n).2, hTurn, Nat.cast_add, Nat.cast_one]

end RealAnt

end AntHighway
