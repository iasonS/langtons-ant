# Programs

Two programs decide one case at a time: does a rule have a highway of period P and shift (sx, sy)? The third, `dfs/`, searches every turn word up to a period bound, with no shift list.
Result files named below are in the evidence archive, `evidence/history/` (not in git, not yet published). Their paths are relative to that folder. [`history/README.md`](../history/README.md) sums them up.

Tools: `kissat` and `cadical` are found on PATH, or set the environment variables `KISSAT` and `CADICAL` (the runs used Kissat 4.0.4 and CaDiCaL 3.1.0). `drat-trim` and a LRAT checker were used for proofs.

| Program | What it does | How it was used on 22 Nov | Key numbers | Result files |
|---|---|---|---|---|
| `enc.py` (the first program) | Writes the SAT formula (DIMACS) for "rule has a highway of period P, shift (sx,sy)", phase fixed at a height record. `python3 -I programs/enc.py RL 20 0 -2 out.cnf` | Every even period 2..104 and every shift for RL (12,753 cases), then 106..142; also RLR, RLL and other rules. Kissat solved each file; drat-trim checked the "no" answers. | Cases below 104: 12,051 UNSAT. At 104: 701 UNSAT, shift (2,-2) has 2 words. CNF for (104,2,-2): 28,222 variables, 186,784 clauses (with the two blocking clauses). Solver time for the RL sweep 2..104: 3,636.5 s in total, slowest case 179.8 s. | `research/sat/r3/rl_2_60.jsonl`, `research/sat/r3/rl_62_102.jsonl`, `research/sat/r3/rl_104.jsonl` |
| `core.py` (the second program, argument in `PROOF.md`) | Same question, written separately with a different encoding (move bits, no position variables). `python3 -I programs/core.py RL 20 0 -2` prints a result with `'res': 'UNSAT'`. Has a second phase form (diagonal record). | Height-record sweep (12,753 cases) and diagonal-record sweep (25,506 instances), each "no" answer checked with drat-trim. | Height form: 12,051 UNSAT below 104; at 104, 701 UNSAT and (2,-2) has 2 words. CNF for (104,2,-2): 31,082 variables, 155,471 clauses. Kissat total 3,507 s (height form), 3,107 s (diagonal form). Diagonal form at 104: words found for A(2,-2) and B(2,-2), 2 each. | `research/sat2/results/sweep_RL.jsonl`, `research/sat2/results/sweepD_RL.jsonl`, `research/sat2/results/drat_RL.jsonl`, `research/sat2/results/dratD_RL.jsonl` |
| `dfs/` (`dfs.c`, `one.sh`) | Plain search with no SAT solver: depth-first over turn words straight from the definition of a highway, no shift list and no record normal form. Build `gcc -O2 -o dfs dfs.c`; run `./dfs RL 20` or `./one.sh K` for shard K of 256 (depth 50). | RL to period 50, 256 shards. | 410,933,882,379 nodes, 127,994,391,611 closure tests, 0 highways found. | `research/final104/dfs/dfs50.out` (one DONE line per shard) |

`one.sh` runs from its own folder and appends to `dfs50.out` there.

Notes
- The first two programs share the idea of a normal form but not code. The paper reduction behind both is [`PROOF.md`](../PROOF.md).
- A re-check by a driver written afterwards (CaDiCaL, own shift list) is in `research/final104/sample/out.jsonl`.
- `python3 -I programs/core.py RL 20 0 -2` was run with `KISSAT` set to a local Kissat and gave `'res': 'UNSAT'`; `enc.py` on the same case gives a CNF that Kissat reports `UNSATISFIABLE`.
- `core.py` writes its CNF files to `programs/tmp/` (not in git).
