# Earlier solver runs (22 Nov 2026)

Every number below was read from a raw result file. The file is named after it, by its path relative to `evidence/history/`.
That folder is the local evidence archive: it is not in git, and it is not published yet. So these raw files are not in this repository.
"Case" means one pair (period, shift). "UNSAT" means the solver answered that no highway exists for that case.

Contents
1. First program, sweep
2. Second program, sweeps
3. Proof checks with drat-trim
4. Final checker, sample
5. Plain search to period 50
6. Counter-example hunt
7. Solver-only results above 104
8. RLR and RLL
9. Other rules with highways seen

## 1. First program (`programs/enc.py`), sweep
- RL, every even period 2..104, every shift: 12,051 cases below 104, all UNSAT (2,600 for periods 2..60 and 9,451 for 62..102). `research/sat/r3/rl_2_60.jsonl`, `research/sat/r3/rl_62_102.jsonl`
- Period 104: 702 cases; 701 UNSAT, one with an answer (shift (2,-2)) that holds 2 words, both found by Kissat. `research/sat/r3/rl_104.jsonl`
- Solver time for these 12,753 cases: 3,636.5 s in total; slowest case 179.8 s (the one at (104,2,-2)). Same files.
- An earlier run of the same sweep (periods 62..102: 9,451 UNSAT; 104..130: 12,446 rows, 12,445 UNSAT and the same one SAT case) gives the same answers. `research/sat/results/rl_62_102.jsonl`, `research/sat/results/rl_104_up.jsonl`

## 2. Second program (`programs/core.py`), sweeps
- Height-record form: 12,753 cases; 12,051 UNSAT below 104; at 104, 701 UNSAT and shift (2,-2) SAT with 2 words. `research/sat2/results/sweep_RL.jsonl`
- Kissat time 3,507 s in total for that sweep; CNF for (104,2,-2): 31,082 variables, 155,471 clauses. Same file.
- Diagonal-record form: 25,506 instances; 24,102 UNSAT below 104; at 104, 1,402 UNSAT and two SAT instances, A(2,-2) and B(2,-2), each with 2 words. `research/sat2/results/sweepD_RL.jsonl`
- Kissat time 3,107 s in total, slowest instance 20.6 s. Same file.
- Case by case against the first program's three files (2,600 + 9,451 + 702 cases): 12,753 agree, 0 disagree. `research/sat2/results/compare_first_program.json`

## 3. drat-trim checks
- First program, periods 2..102: 12,051 proofs VERIFIED. `research/sat/results/drat_rl_2_102.jsonl`
- First program, period 104: 701 proofs VERIFIED; the one other row is the SAT case (104,2,-2). `research/sat/results/drat_rl_104.jsonl` Together 12,752.
- The "no third word" check at (104,2,-2) (formula plus the 2 blocking clauses): Kissat UNSAT, drat-trim VERIFIED. `research/satproof/third104.log` (step C: Kissat UNSAT, drat-trim VERIFIED, 28,222 variables, 186,784 clauses). Negative control: the same proof against the file without blocking clauses (satisfiable) gives NOT VERIFIED (step D, same log).
- Second program, height form: 12,753 of 12,753 VERIFIED. At (104,2,-2) the checked formula has the two words blocked (no third word); its proof, 123.0 MB, is the largest. `research/sat2/results/drat_RL.jsonl`
- Second program, diagonal form: 25,506 of 25,506 VERIFIED, largest proof 16.3 MB; a second pass over the 11,900 instances with period <= 80 is also all VERIFIED. `research/sat2/results/dratD_RL.jsonl`, `research/sat2/results/dratD_RL_recheck.jsonl`
- A separate run regenerated the first program's 12,752 UNSAT cases and checked them again: 12,752 VERIFIED, no row differs, formula sizes equal the first program's in 12,752 of 12,752, no empty proof, total proof size 8.02 GB (deleted after checking). `research/satproof/results.tsv`, `research/satproof/summary_main.txt`
- A later run with CaDiCaL LRAT proofs and the cake_lpr checker covers all 12,753 cases; it is described in [`sat/results/SUMMARY.md`](../sat/results/SUMMARY.md) in this repository, not in `evidence/history/`.

## 4. Final checker, sample
- Own driver, CaDiCaL, own shift list: 2,122 tasks over 1,061 cases (359 below 104, 702 at 104). Both encoders: 1,060 UNSAT answers each, and the one remaining case (104,2,-2) SAT on both with 2 words. `research/final104/sample/out.jsonl`
- 50 randomly chosen cases (40 uniform, 10 among the slowest; periods 26..104) re-run with two proof pipelines: Kissat + drat-trim VERIFIED 50 of 50, CaDiCaL LRAT + lrat-check VERIFIED 50 of 50, formula hash equal to the recorded one in 50 of 50. `research/final104/drat/out.jsonl`

## 5. Plain search up to period 50 ([`programs/dfs`](../programs/README.md))
- RL, 256 shards, all finished: 410,933,882,379 nodes, 127,994,391,611 closure tests, 0 highways found. `research/final104/dfs/dfs50.out`

## 6. Counter-example hunt
Start from a small picture, run the ant, classify the end. Result for all 59,676,657 pictures: every one ends on the classic period-104 highway, 0 other, 0 unresolved, largest onset 233,232 steps. `research/final104/hunt/hunt.jsonl` (677 shards)
- All 5x5 pictures with at most 12 cells: 16,777,216 (64 shards).
- All 5x5 pictures with more than 12 cells: 16,777,216 (64 shards).
- 7x7 window, 1 to 6 cells: 16,122,225 (49 shards).
- Random pictures, seeds 1..500: 10,000,000.

## 7. Solver-only results above 104 (RL)
No highway at any even period from 106 to 142 (every shift of the list). Kissat answers; they are not all proof-checked (a sample is, below).
- 106..130: 11,744 UNSAT in the first sweep above 104 (row count of that file is 12,446: 702 at 104 and 11,744 above). `research/sat/results/rl_104_up.jsonl`
- 132..140: 5,952 UNSAT; one case (140,2,-2) was killed and is not an answer. `research/sat/r2/rl_132_up.jsonl` Re-run of that case: UNSAT. `research/sat/r2/rl_140_22.jsonl`
- 142: 1,296 UNSAT. `research/sat/r3/rl_142.jsonl`
- Re-runs of 106, 108: 1,485 UNSAT; 120: 930 UNSAT; 130: 1,089 UNSAT. `research/sat/r3/rl_106_108.jsonl`, `research/sat/r3/rl_120.jsonl`, `research/sat/r3/rl_130.jsonl`
- Proof-checked samples: 195 cases for periods 106..130 and 60 for 132..140, all verified (`research/sat/r2/drat_sample_rl_106_130.jsonl`, `research/sat/r2/drat_sample_rl_132_140.jsonl`); 12 for 142 verified (`research/sat/r3/drat_sample_rl_142.jsonl`).

## 8. RLR and RLL
- RLR: no highway for any period 2..120, all UNSAT by Kissat: 2,600 for 2..60 (`research/sat/r3/rlr_2_60.jsonl`), 12,422 for 62..110 (`research/sat/results/rlr_62_up.jsonl`), 4,352 for 112..120 (`research/sat/r2/rlr_112_up.jsonl`). The one other row there (114, shift (13,-7)) was a solver crash; Kissat and CaDiCaL both answer UNSATISFIABLE on a re-run (`research/sat/l3/rlr114_kissat.log`, `research/sat/l3/rlr114_cadical.log`). A sample of 150 RLR cases (62..110) is verified (`research/sat/r2/drat_sample_rlr_62_110.jsonl`).
- RLL: no highway for any period 2..80: 5,950 UNSAT in the first program (`research/sat/r3/rll_2_80.jsonl`), 5,950 UNSAT in the second (`research/sat2/results/x_RLL.jsonl`).

## 9. Other rules with highways seen
- By plain simulation of the ant from an empty grid: 66 rules found with a highway in the run for 2 to 8 letters, 328 rules in the run for 9 to 11 letters; periods seen from 18 up to 394. `research/sat2/known_2_8.jsonl`, `research/sat2/known_9_11.jsonl`
- By solver, highways found at: RRL period 18; RRRL 52; RRRRL 34 and 68; RRLLRLR 34 and 42; all other cases of those ladders UNSAT. `research/sat2/results/x_RRL.jsonl`, `research/sat2/results/x_RRRL.jsonl`, `research/sat2/results/x_RRRRL.jsonl`, `research/sat2/results/x_RRLLRLR.jsonl`
