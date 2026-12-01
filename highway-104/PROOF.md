# PROOF.md — "rule RHO has a highway of period P" as a finite problem

The argument behind the second program, `programs/core.py`, written without looking at the first one (`programs/enc.py`).
It is written in the first person by the AI that wrote `core.py`.
Everything below is used by `core.py`.
The Lean proof (`lean/AntHighway/`) formalises sections 0 to 9, in the directions the theorem needs: the lemmas for
any rule, the final theorems for RL. The table below says where, and where Lean takes a different step.
Section 10 is not formalised.

## Contents
- Where each part is formalised
0. Conventions and definition
1. Lemma 1: which periods and shifts are possible
2. Lemma 2: turning the plane keeps the rule (mirroring does not)
3. Lemma 3: one quadrant is enough
4. Lemma 4: start the period at a height record
5. Theorem A: the normal form (a finite problem), and how many normal words one highway has
6. Bounded region and the picture at the start of the period
7. The CNF, and Theorem B: models of the CNF = normal words, one to one
8. What a finished sweep proves, and what it rests on
9. Remarks: finite seed, real ants, unused options, how this differs from the obvious road
10. A second normal form (diagonal record), used for a second sweep

## Where each part is formalised

Files are in `lean/AntHighway/`. Names are in the namespace `AntHighway`; `Enc` and `EncSound` are sub-namespaces.

| Section | Lean file | Names |
|---|---|---|
| 0. Definition (H1)-(H3) | `Defs.lean` | `dir`, `turnHead`, `visits`, `IsHighway`, `hTurn`; the real ant: `State`, `step`, `run`, `turnAt`, `EventuallyHighway` |
| 1. Lemma 1 | `Basic.lean` | `IsHighway.even_P`, `IsHighway.shift_parity`, `IsHighway.shift_bound`, `mem_shifts` |
| 2. Lemma 2 | `Rotate.lean` | `rot_dir`, `IsHighway.rotate`, `IsHighway.rotate_iter`, `hTurn_rotate_iter` |
| 3. Lemma 3, S(P) | `Normal.lean`, `Rotate.lean`, `Sanity.lean` | `InQ`, `rot`, `shifts`, `casesBelow104`; `exists_rot_inQ`; `casesBelow104_length` (12,051), `shifts_104_length` (702) |
| 4. Lemma 4 | `Record.lean` | `IsHighway.shift_time`, `IsHighway.lower_far_back`, `IsHighway.exists_record` |
| 5. Normal words; Theorem A, "=>" | `Normal.lean`, `NormalForm.lean` | `walkX`, `walkY`, `wq`, `wtau`, `wF`, `wB`, `wcol`, `IsNormalWord`; `IsHighway.normalWord` |
| 5. Theorem A, "<=" | `Converse.lean` | `highway_of_normalWord` |
| 5. Corollary (number of normal words) | not formalised | not needed |
| 6. Region, start picture | `Encode.lean`, `EncodeSound/Word.lean` | `Enc.inXR`, `Enc.inYR`, `Enc.inReg`, `Enc.inCells`, `Enc.nextJ`; `EncSound.wq_inReg`, `EncSound.wF_eq_zero`, `EncSound.wB_of_nextJ_none`, `EncSound.wB_of_nextJ_some` |
| 7. The CNF | `Encode.lean`, `Cnf.lean` | `encode` (families `Enc.famC1`, `famC2`, `famC3start`, `famWalkX`, `famRowsX`, `famWalkY`, `famRowsY`, `famC4start`, `famC4visit`, `famC5`, `famC6`), `Enc.decode`; `varE`, `varU`, `varT`, `blockClause` |
| 7. Theorem B, "a normal word extends to a model" | `EncodeSound.lean`, `EncodeSound/Families.lean`, `EncodeSound/Generic.lean` | `encode_satisfiable`; `EncSound.famC1_sat` and the others (one `_sat` lemma per family), `EncSound.blockClause_sat` |
| 7. Theorem B, "every model is a normal word, extended in one way" | not formalised | not needed; tested by `sat/tests/enum_models.py` and `sat/tests/compare_rules.py` |
| 8. What a sweep proves | `Cert.lean`, `Sanity.lean`, `Statements.lean`, `Main.lean` | `certCNF`, `certCases`, `CertFacts`; `certFacts_iff`; `NoHighwayBelow104`, `Highway104IsClassic`; `rl_no_highway_below_104`, `rl_highway_104_is_classic`, `main_theorem` |
| 8. The two known words at P = 104 | `Known.lean`, `Classic.lean` | `classicWord`, `knownWords`; `classicWord_eq_string`, `known_tau`, `known_tau_shift` (one highway: the second word is the first started 10 steps later), `known_normal`, `ClassicCheck.wB_diag` |
| 9. Real ants | `RealAnt.lean` | `highway_of_eventually` |
| 9. Finite seed | `RealAnt.lean`, `Statements.lean`, `Main.lean` | `run_of_highway`; `ClassicExists`; `rl_classic_exists` |
| 10. Diagonal record | not formalised | used only for a second solver sweep |
| The empty-grid ant (not a section here; README, "The result") | `Statements.lean`, `Blank/Sim.lean`, `Blank/Check.lean`, `Record.lean`, `Classic.lean`, `Blank.lean` | `blank`, `BlankEntersClassic`; `BlankSim.BitState`, `BlankSim.rel_run`, `BlankSim.checkFrom_spec`, `BlankSim.kernel_check`; `IsHighway.translate`; `rl_turnR`; `BlankAux.follow`, `BlankAux.isHighway_pB`, `rl_blank_classic` |

Where Lean takes a different step:

- Section 5, the corollary (how many normal words): not formalised, not needed.
- Section 7, Theorem B: Lean proves only that a normal word extends to a model. The converse is not needed.
- Section 8, P = 104: Lean does not list all models. It uses one problem with the two known words blocked.
- Section 9, real ants: the Lean proof uses an escape time in place of the bound t0 + (M+1) P.
- The empty-grid ant is outside this argument. Lean runs a fast simulator in the kernel, then shows that the ant
  follows the classic highway from step 9,977 on (`Blank.lean`).

## 0. Conventions and definition

As in `lib/ant.js` (the simulator of the 22 Nov runs, kept in the evidence archive as `evidence/history/lib/ant.js`, not in git) and in
`lean/AntHighway/Defs.lean`: x grows right, y grows DOWN. Headings 0 up (0,-1), 1 right (1,0), 2 down (0,1), 3 left (-1,0);
d(h) is the unit vector of heading h. Turn R: h -> h+1 mod 4. Turn L: h -> h-1 mod 4.
Rule RHO in {L,R}^n; colour c turns RHO[c].

A **highway** of period P >= 1 and shift s != (0,0) is a pair of maps p: Z -> Z^2, h: Z -> Z/4 with

- (H1) p(t+P) = p(t) + s and h(t+P) = h(t) for all t;
- (H2) h(t+1) = h(t) + tau(t) with tau(t) in {+1 (R), -1 (L)}, and p(t+1) = p(t) + d(h(t+1));
- (H3) tau(t) = RHO[c(t)], where c(t) = N(t) mod n and N(t) = #{ t' < t : p(t') = p(t) }.

h(t) is the heading when the ant stands on p(t) before turning. (H3) is "blank background, colour = number of
earlier visits". N(t) is finite: by (H1) the times t' = r' + kP of one residue r' sit on the distinct cells
p(r') + k s, so each residue visits a given cell at most once and N(t) <= P.

The **turn word** is tau(0..P-1), extended with period P.

## 1. Lemma 1 (periods, shifts)

P is even. With M = P/2 and s = (sx, sy): sx = sy = M (mod 2), |sx| <= M, |sy| <= M.

Proof. Every step changes h by +-1, so headings alternate between vertical and horizontal; h(t+P) = h(t) forces P
even. Moves therefore alternate too: among P consecutive moves exactly M change x by +-1 and M change y by +-1.
A sum of M terms +-1 is = M mod 2 and at most M in size. QED.

So odd periods do not exist for any rule, and for even P the shift lies in a finite set.

## 2. Lemma 2 (turning the plane)

Let rot(x,y) = (-y, x). Then rot(d(h)) = d(h+1) for all h (check: (0,-1)->(1,0)->(0,1)->(-1,0)->(0,-1)).
If (p,h) is a highway of RHO with shift s, then (rot p, h+1) is a highway of RHO with shift rot(s), the same P and
the SAME turn word.

Proof. (H1) holds because rot is linear. (H2): the turns tau are unchanged and rot p(t+1) = rot p(t) + d(h(t+1)+1).
(H3): rot is a bijection of the cells, so p(t') = p(t) iff rot p(t') = rot p(t); N(t), c(t) are unchanged. QED.

Mirroring (x,y) -> (-x,y) swaps R and L in (H2). It maps a highway of RHO to a highway of the letter-swapped rule.
For RL that is LR, a different rule, so mirroring is NOT used anywhere. Time shifts and translations of the plane
obviously keep (H1)-(H3).

## 3. Lemma 3 (quadrant)

Q = {(x,y): x >= 0, y < 0}. The four sets Q, rot Q = {x>0, y>=0}, rot^2 Q = {x<=0, y>0}, rot^3 Q = {x<0, y<=0}
are disjoint and cover Z^2 minus the origin. So every s != 0 has exactly one of its four turns in Q.

S(P) := { (sx,sy) : sx >= 0, sy < 0, sx = sy = M (mod 2), sx <= M, -sy <= M }.  |S(P)| = floor((M+1)^2 / 4).
Sum over even P = 2..102: 12,051 cases. P = 104: 702 cases.

## 4. Lemma 4 (height record)

Let (p,h) be a highway with sy < 0, and write p(t) = (x(t), y(t)). Then there is a time t0 with
y(t') > y(t0) for every t' < t0.

Proof. y(r + kP) = y(r) + k sy. For any t the set { y(t') : t' <= t } is bounded below (k -> -infinity makes y
grow) so mu(t) = min_{t' <= t} y(t') exists; mu is non-increasing and tends to -infinity as t -> +infinity.
Take t0 with mu(t0) < mu(t0 - 1). QED.

Shift time and translate so that t0 = 0 and p(0) = (0,0). Then

- (R1) y(t') > 0 for all t' < 0. In particular y(-1) = 1, so the move into p(0) went up: **h(0) = up**.
- (R2) for 0 <= r < P: y(r) = y(r - P) + sy > sy.
- (R3) p(P) = s and h(P) = up.

Count of records. Steps are unit steps, so each record lowers mu by exactly 1, and mu(t+P) = mu(t) + sy.
So every window of P consecutive times contains exactly |sy| records.

## 5. Theorem A (normal form)

Let P = 2M. A **normal word** for (RHO, P, s), s in S(P), is a pair of bit strings e_0..e_{M-1}, u_0..u_{M-1} such
that, with X_0 = Y_0 = 0, X_{m+1} = X_m + (e_m ? +1 : -1), Y_{m+1} = Y_m + (u_m ? -1 : +1),
q(2m) = (X_m, Y_m), q(2m+1) = (X_{m+1}, Y_m):

- (N1) X_M = sx, Y_M = sy, u_{M-1} = 1;
- (N2) Y_m > sy for 0 <= m < M;
- (N3) for every r in [0,P): tau(r) = RHO[c(r)], where
  tau(2m) = R iff (u_{m-1} = e_m) with u_{-1} := 1;  tau(2m+1) = R iff (e_m != u_m);
  F(z) = #{ r in [0,P) : q(r) = z };  B(z) = sum_{j >= 1} F(z + j s);
  c(r) = ( B(q(r)) + #{ r' < r : q(r') = q(r) } ) mod n.

**Theorem A.** RHO has a highway of period P iff P is even and some s in S(P) has a normal word.

Proof, =>. Take a highway. By Lemma 1 P is even. Turn the plane (Lemmas 2, 3) so that s is in Q; by Lemma 1 it is
in S(P). Normalise the phase by Lemma 4. Now h(0) = up, so step 0 turns onto a horizontal heading: even moves are
horizontal, odd moves vertical. Put e_m = [move 2m goes right], u_m = [move 2m+1 goes up]. Then p(r) = q(r) on
[0,P). (N1) is (R3) (h(P) = up says the last move P-1 went up). (N2) is (R2) for the times 2m and 2m+1.
Turn formulas: on an up heading R leads to right, on a down heading R leads to left, so tau(2m) = R iff
(came up) = (goes right); the heading before step 0 is up, hence u_{-1} := 1. On a right heading R leads to down, on a
left heading R leads to up, so tau(2m+1) = R iff (goes right) != (goes up). Count: for r in [0,P) the earlier
visits to p(r) are t' = r' + kP < r with p(r') + k s = p(r). k >= 1 is impossible (t' >= P > r). k = 0 gives the
r' < r with q(r') = q(r). k = -j <= -1 gives q(r') = q(r) + j s, in total sum_j F(q(r) + j s) = B(q(r)).
So N(r) = B(q(r)) + #{r' < r: q(r') = q(r)} and (H3) is (N3).

Proof, <=. Given a normal word put p(r + kP) = q(r) + k s and let h(t+1) be the heading of move t. Because
u_{M-1} = 1 the heading at time P is up = h(0), so headings are P-periodic and the turn at time 0 is the one
computed with u_{-1} = 1. (H1), (H2) hold, s != 0 because sy < 0, and (H3) is (N3) by the same count. QED.

**Corollary (how many normal words per highway).** Take a highway class (all turns of the plane and all phases)
whose turn word has smallest period P0, and let P = d P0. Its net turn over P0 steps is 0 mod 4 (otherwise the
displacements of the d blocks would be turned copies of each other with a non-trivial turn and would add to 0,
against s != 0), so the path itself has period P0 and shift s/d. After turning s into Q there are exactly |sy|/d
record times in a window of P0, and two record phases give the same word iff they differ by a multiple of P0.
So the class has exactly **|sy|/d** normal words at period P, all for the same s.
Example: the classic RL highway (P = 104, shift (2,-2) after turning, d = 1) must appear as exactly 2 normal words.

## 6. Bounded region, start picture

Necessary ranges for a normal word (m moves done, M - m left, parity, and (N2)):

- X_m in XR(m) = { a : a = m mod 2, |a| <= m, |a - sx| <= M - m };
- Y_m in YR(m) = { b : b = m mod 2, |b| <= m, |b - sy| <= M - m, and b > sy if m < M }.

Reg(2m) = XR(m) x YR(m), Reg(2m+1) = XR(m+1) x YR(m). q(r) is in Reg(r). Cells := union of Reg(r), r in [0,P).
Every visit of the period is inside Cells, so F(z) = 0 outside Cells. All cells of Cells have y > sy.

Start picture. B(z) is the number of visits to z before time 0, i.e. the picture the ant finds at the start of the
period; it is what the earlier periods left on blank ground. For z in Cells let next(z) = z + j0 s with the smallest
j0 >= 1 such that z + j0 s is in Cells (the y-coordinate drops by |sy| each time, so only finitely many j have
y > sy). Then

- if next(z) does not exist: F(z + j s) = 0 for all j >= 1, so B(z) = 0;
- else F(z + j s) = 0 for 1 <= j < j0, so B(z) = F(next(z)) + B(next(z)) = (final count of next(z) at time P).

So: the start colour of a cell is the end colour of the next cell ahead along s, and 0 if there is none.
The recursion is well founded because y strictly drops.

## 7. The CNF and Theorem B

Variables: e_m, u_m (M each); T_r (r < P, true = R); X[m][a] for a in XR(m), Y[m][b] for b in YR(m), m = 0..M;
for each cell z in Cells with its visitable times r_1 < ... < r_k (the r with z in Reg(r)): colour rows
g^0(z), ..., g^k(z), each a one-hot vector over the n colours.

Clauses:

- (C1) u_{M-1}.
- (C2) T_0 <-> e_0;  T_{2m} <-> (u_{m-1} <-> e_m) for m >= 1;  T_{2m+1} <-> (e_m xor u_m).
- (C3) X[0][0], Y[0][0]. For every m < M and a in XR(m): X[m][a] and e_m -> X[m+1][a+1] (if a+1 is not in XR(m+1):
  X[m][a] -> not e_m); same with not e_m and a-1. For every a' in XR(m+1): X[m+1][a'] and e_m -> X[m][a'-1] (or the
  forbidding binary clause), same with not e_m and a'+1. Same for Y with u_m (true = y decreases).
  Plus "at least one" and pairwise "at most one" on every row X[m], Y[m] (implied, see proof).
- (C4) each g^i(z) exactly one colour.
- (C5) for the i-th visitable time r_i of z = (a,b), with x = X[..][a], y = Y[..][b] the two literals meaning
  "the ant is at z at time r_i": for every colour k:
  x and y and g^{i-1}_k -> g^i_{k+1 mod n};  not x and g^{i-1}_k -> g^i_k;  not y and g^{i-1}_k -> g^i_k;
  x and y and g^{i-1}_k -> (T_{r_i} if RHO[k] = R else not T_{r_i}).
- (C6) g^0(z) = g^{last}(next(z)) colour by colour; if next(z) does not exist, g^0(z) = colour 0.

**Theorem B.** The assignments of (e,u) that extend to a model of the CNF are exactly the normal words of
(RHO, P, s), and each extends in exactly one way.

Proof. Take a model, and let X_m, Y_m, q, tau be the walk and turns computed from its e, u.
(a) By induction on m: X_m is in XR(m) and X[m][a] is true iff a = X_m. m = 0: unit clause, XR(0) = {0}.
Step: the forward clause of the actual bit makes X[m+1][X_m +- 1] true, or is a violated binary clause if that
value is outside XR(m+1); so the value is inside and its variable true. If X[m+1][a'] is true, the backward clause
of the actual bit makes X[m][a' -+ 1] true, so a' -+ 1 = X_m, i.e. a' = X_{m+1}. Same for Y. Because
XR(M) = {sx}, YR(M) = {sy} and YR(m) lies above sy for m < M, (N1) (with C1) and (N2) hold. The row clauses
"exactly one" are satisfied by this, so they cut nothing.
(b) By (C2), T_r is true iff tau(r) = R.
(c) By (a), "x and y" in (C5) is true iff q(r_i) = z, and the ant can be at z only at a visitable time. So by (C4),
(C5): g^i(z) = g^0(z) + #{ j <= i : q(r_j) = z } mod n, and g^{last}(z) = g^0(z) + F(z).
(d) By (C6), section 6 and induction along decreasing y: g^0(z) = B(z) mod n.
(e) So when the ant is at z = q(r), r = r_i, the row g^{i-1}(z) is c(r) of (N3), and the last clause of (C5)
gives tau(r) = RHO[c(r)]. Hence (e,u) is a normal word.
Conversely a normal word, with every other variable set to its meaning (a)-(d), satisfies every clause (the ranges
of section 6 are necessary, so no forbidding clause fires). And (a)-(d) show the other variables are forced. QED.

Consequence: blocking the (e,u) part of each model and asking again enumerates ALL normal words; "no model" means
no normal word.

Numbering. `core.py` numbers the variables in the order it creates them. The Lean `encode` numbers them by formula,
with gaps (`ADR.md`, ADR-003); e_m, u_m, T_r get the same numbers in both (`Cnf.lean`). The two CNFs are equal up to
renaming of the variables and the order of the clauses (`sat/tests/compare_core.py`, all 12,753 cases).

## 8. What a finished sweep proves, and what it rests on

If the CNF of (RL, P, s) has no model for every even P in 2..102 and every s in S(P), then by Theorems A and B
RL has no highway of period < 104 (odd periods: Lemma 1). At P = 104 the list of all models over all s in S(104),
grouped by cyclic class of the turn word, is the list of all highways of period 104 up to turning and phase;
by the corollary a class with d = 1 shows up exactly |sy| times.

Proved here (on paper): sections 1-7. Proved in Lean: the parts in the table at the top, enough for
`main_theorem : (CertFacts → NoHighwayBelow104 ∧ Highway104IsClassic) ∧ ClassicExists`.

The Lean proof uses P = 104 in a blocked form. At (104, (2,-2)) the CNF gets two extra clauses that forbid the two
known words, and every one of the 702 problems at P = 104 has no model. So every highway of period 104 has one of the
two known words as its normal word, and both read the classic turn word (`known_tau`).

Computed: the solver's answers. They rest on
- the CNF. In the Lean proof it is `encode` (`lean/AntHighway/Encode.lean`), and Lean proves the direction the
  theorem needs: a normal word, with every other variable set to its meaning, satisfies every clause
  (`encode_satisfiable`). It is the same CNF as `core.py`'s, up to renaming of the variables and the order of the
  clauses, checked on all 12,753 cases by `sat/tests/compare_core.py`. (`core.py` itself is tested against brute
  force and known highways, not formally verified.)
- the "no model" answers. For the Lean proof, CaDiCaL wrote an LRAT proof for each of the 12,753 printed problems, and
  cake_lpr, a verified checker, checked all of them (`sat/README.md`). The sweeps of 22 Nov used kissat, with the
  "no model" answers checked by drat-trim (`history/README.md`). "Model" answers are re-checked by the definition and
  by the real ant, so they do not rest on the solver.

## 9. Remarks

**Finite seed.** A cell the ant visits at t >= 0 is q(r) + k s, k >= 0. It has a visit before time 0 only if
q(r) + k s = q(r') - j s with j >= 1, so (k + j) s = q(r') - q(r) and k + j <= M. Finitely many cells: a highway
can be started from a finite picture. `check.js` (22 Nov; kept in `evidence/history/research/sat2/`, not in git)
builds exactly this picture and runs the shared ant on it. Lean: `run_of_highway`.

**Real ants.** If a real ant on a finite picture satisfies (H1), (H2) for t >= t0, then for t >= t0 + (M+1) P the
earlier visits to p(t) in the periodic extension are all at times >= t0 (a visit j periods back needs j <= M) and
p(t) is outside the old debris, so the real colour is c(t): the periodic extension is a highway.
Lean: `highway_of_eventually`. Its proof uses an escape time (after it, the ant never meets the old picture or the
cells it visited before t0) in place of the bound t0 + (M+1) P.

**Unused options.** `core.py` can add "ant is here" helper variables (`aux`) and forbidden-factor clauses on the
turn word (`fmax`). Both were measured slower and are OFF in every run reported. They are not covered by section 7.

**How this differs from the obvious road** (simulate P steps on an unknown picture, one position variable per cell
and time, demand "end picture = start picture shifted"): (1) the phase is pinned at a height record, which fixes
the heading, removes the axis choice and gives the half-plane y > sy for free, and makes "blank ground ahead" exact
(cells with nothing ahead along s start at 0); (2) the path is two interleaved one-dimensional walks, one-hot per
coordinate, no per-cell position variables; (3) a cell has a colour variable only at the times it can be visited;
(4) every highway has a known number of normal words (|sy|/d), which is an extra consistency check on the count.
I did not read the first program, so I cannot say how much of this it shares.

## 10. A second normal form: diagonal record

Why. After the main sweep I compared with the first program's result files. Its case keys and its words are the same
as mine, so it uses the same quadrant and the same height-record phase. To have a road that really differs, the sweep
was repeated with another way to pin the phase. Same lemmas 1-3, a different Lemma 4, a different region, a different
case list, a different number of words per highway.

**Lemma 4' (record of any direction).** Let (p,h) be a highway with shift s and let w in Z^2 with <s,w> > 0.
Put f(t) = <p(t), w>. Then there is t0 with f(t') < f(t0) for all t' < t0.
Proof: as Lemma 4 with max instead of min: f(r + kP) = f(r) + k <s,w>, so max_{t' <= t} f(t') exists, is
non-decreasing and unbounded; take a time where it strictly grows. QED.
After shifting so that t0 = 0, p(0) = 0: (R1') f(t') < 0 for t' < 0; (R2') f(r) = f(r-P) + <s,w> < <s,w> for
0 <= r < P; and the move into p(0) is a unit vector d with <d,w> > 0.

**Diagonal form.** Turn the plane so that s0 = s is in Q (so s0 in S(P)) and take w0 = (1,-1): <s0,w0> = s0x - s0y > 0.
The unit moves with <d,w0> > 0 are "right" and "up". So at the record time 0 the heading is up or right.

- Case A, heading(0) = up. Instance A(s0): shift s0, direction (1,-1), heading(0) = up.
- Case B, heading(0) = right. Turn the plane back by rot^-1 (x,y) -> (y,-x) (Lemma 2 with rot^-1: headings go
  down by one, right becomes up, turn word unchanged). Shift becomes (s0y, -s0x), and since
  <p,w0> = <rot^-1 p, rot^-1 w0> the record direction becomes rot^-1 (1,-1) = (-1,-1).
  Instance B(s0): shift (s0y, -s0x), direction (-1,-1), heading(0) = up.

A **normal word of an instance (s, w)** is defined as in section 5 with (N2) replaced by
(N2') <q(r), w> < <s, w> for 0 <= r < P.
Sections 5 "<=" and the count N(r) = B(q(r)) + #{r' < r} did not use (N2), so every normal word of any instance is a
highway, and by Lemma 4' every highway of period P gives a normal word of A(s0) or B(s0) for exactly one s0 in S(P).

**Theorem A'.** RHO has a highway of period P iff P is even and for some s0 in S(P), A(s0) or B(s0) has a normal word.

Count: a record raises the running maximum of f by exactly 1 (unit steps, <d,w0> = 1), so a window of P times has
exactly s0x - s0y records. A highway class has **(s0x - s0y)/d** normal words over A(s0) and B(s0) together.
Example: RL at 104 must give exactly 4 (against 2 in the height form).

**CNF for an instance (s, w)** (`Enc(..., rec=w)` with w != (0,-1)): as section 7, except
- YR(m) has no "b > sy" condition (the strip is no longer horizontal);
- for every time r < P and every (a,b) in XR x YR of that time with <(a,b), w> >= <s, w>: the binary clause
  "not X[..][a] or not Y[..][b]", and that cell-time gets no colour row. Reg(r) is the rest;
- next(z) = z + j0 s for the smallest j0 in 1..2M+2 with z + j0 s in Cells (all cells have |a|, |b| <= M, so larger
  j cannot land in Cells). The recursion B(z) = F(next(z)) + B(next(z)) is well founded because <z, s> strictly grows.
Theorem B holds with the same proof: (a) the walk is in XR/YR and, by the binary clauses, in the strip, so every
visit is in Cells; (b)-(e) unchanged; the converse holds because a normal word of the instance violates none of the
binary clauses.

Checks specific to this form: `rec=(0,-2)` (same half-plane as the default, but through the general code path) gives
the same words as the default on 4 cases; `validateD.py` (brute force, rules of 2..6 letters, P <= 24);
`whitebox.py ... D` (random walks). The default `rec=(0,-1)` path is byte-identical to the encoder used for the main
sweep (sha256 of 5 CNFs before and after the change). `validateD.py` and `whitebox.py` are 22 Nov scripts, kept in
`evidence/history/research/sat2/`, not in git.

This section is not formalised in Lean. It was used only for a second solver sweep (`history/README.md`, section 2).
