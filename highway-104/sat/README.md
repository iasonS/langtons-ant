# sat/: the 12,753 SAT problems and their check

Contents: 1. Pipeline · 2. Files · 3. Columns of `cert.tsv` · 4. Results · 5. How to re-run · 6. Negative controls · 7. Tests

## 1. Pipeline

`CertFacts` (`lean/AntHighway/Cert.lean`) says that the CNF `certCNF P s` has no solution, for every case of the list `certCases`: 12,051 cases below period 104 and 702 at period 104. This folder shows how that was checked.

```
Lean list certCases (12,753 cases)            emit list
        |
        |  for each case (P, sx, sy):
        v
emit one P SX SY c.cnf                        writes toDimacs (certCNF P s), byte for byte
        |
        v
cadical -q --lrat c.cnf c.lrat                UNSAT = exit code 20 and "s UNSATISFIABLE"
        |
        v
cake_lpr c.cnf c.lrat                         success = the output line "s VERIFIED UNSAT"
        |
        v
one line in results/cert.tsv                  sha256 and size of c.cnf and c.lrat, both outputs
proof kept as evidence/proofs/P_SX_SY.lrat.zst (zstd -19, outside git)
```

`sat/cert_driver.py` runs this, with 14 workers by default (`-j N`).

- It takes the cases from `emit list` and works through them by decreasing period.
- Each child runs under `nice -n 10` with an address-space limit (`prlimit --as`): 8 GiB for emit and CaDiCaL, 16 GiB for cake_lpr. The time limits are 1 h for emit and 2 h each for CaDiCaL and cake_lpr.
- cake_lpr reserves its heap and stack when it starts. Under an address-space limit of 8 GiB it does not start, on any case. 9 GiB was enough for every case we tried, (104, (2, -2)) included.
- A case counts only if CaDiCaL exits with 20 and prints `s UNSATISFIABLE`, and the last `s ` line of cake_lpr is exactly `s VERIFIED UNSAT`. The exit code of cake_lpr is not used: it is 0 even when a check fails.
- Each result line is written and flushed (`fsync`) at once, so a cut run loses no finished case. A failed case goes to `results/failures.tsv`, and a second round retries it.
- It skips every case that already has a line in `results/cert.tsv`. So it resumes after a cut.
- It deletes each CNF and proof from its work folder when the case is done. The CNFs are not kept: `emit` prints them again, byte for byte.

## 2. Files

| File | Contents |
|---|---|
| `cert_driver.py` | The driver of section 1. |
| `results/cert.tsv` | One line per case, 12,753 lines after the header. Columns in section 3. |
| `results/proof_sizes.tsv` | Per case: `P sx sy proof_bytes zst_bytes` (proof size before and after `zstd -19`). |
| `results/SUMMARY.md` | The summary of the run of 29 Nov 2026. |
| `results/failures.tsv` | Failed cases. It does not exist: there were none. |
| `work/` | The driver's scratch folder: one CNF and one proof per running case. Not in git. |
| `tests/common.py` | Shared helpers: the case list in Python, DIMACS reading, the meaning of each variable on both sides. |
| `tests/compare_core.py`, `tests/enum_models.py`, `tests/compare_rules.py`, `tests/timing_hard.py` | Tests of the Lean encoder (section 7). |

## 3. Columns of `cert.tsv`

| Column | Meaning |
|---|---|
| `P` | The period. |
| `sx`, `sy` | The shift (sx, sy), with sx ≥ 0 and sy < 0. |
| `nvars` | The variable count in the DIMACS header: the largest variable number. The Lean numbering has gaps, so fewer variables are used (ADR-003). |
| `nclauses` | The number of clauses. |
| `cnf_sha256` | The sha256 of the problem file printed by `emit one P sx sy`. |
| `cnf_bytes` | The size of that file in bytes. |
| `solver_status` | `UNSAT`: CaDiCaL exited with 20 and printed `s UNSATISFIABLE`. |
| `solve_s` | CaDiCaL wall time in seconds. |
| `proof_bytes` | The size of the binary LRAT proof in bytes. |
| `proof_sha256` | The sha256 of that proof. |
| `cake_output` | The result line of cake_lpr. |
| `check_s` | cake_lpr wall time in seconds. |

The times were measured with 14 cases running at once, so they include the load of the others.

## 4. Results

| Item | Value |
|---|---|
| Cases | 12,753 = 12,051 below period 104 + 702 at period 104. The list equals `emit list`, no duplicates. |
| `solver_status` | `UNSAT` on all 12,753 lines. |
| `cake_output` | `s VERIFIED UNSAT` on all 12,753 lines. |
| Failures | 0. |
| Case (104, (2, -2)) | Includes its two blocking clauses: 155,473 clauses, header 1,769,358 variables (31,082 used). UNSAT, verified. |
| CaDiCaL time | 4,130.5 s in total; slowest case 80.6 s, (104, (2, -2)). |
| cake_lpr time | 1,426.3 s in total; slowest case 19.5 s. |
| Wall time | About 15 min, 14 workers. |
| Problem files | 14.6 GB in total, 651,648,651 clauses; largest header 2,315,458 variables. |
| Proofs | 12.20 GB in total (binary LRAT); largest 333.7 MB, (104, (2, -2)). |
| Proofs, `zstd -19` | 5.49 GB, kept outside git (ADR-006). |
| sha256 of `cert.tsv` | `1f2c276efb7de7aa02cf8ad9493c50eececb1d35a7ff3f1a673d6249261df107` |

Re-checks after the run:

- 20 cases (19 at random, plus (104, (2, -2))) were printed again and run again. The CNF sha256 was equal, CaDiCaL exited with 20, the proof sha256 was equal (CaDiCaL gave the same proof), and cake_lpr printed `s VERIFIED UNSAT`.
- A fresh `emit all` from the committed sources gave all 12,753 files byte for byte.
- Later on 29 Nov 2026, 5 cases were printed and checked once more: (2, (1, -1)), (38, (1, -3)), (100, (2, -2)), (104, (0, -52)) and (104, (2, -2)). All 5 sha256 values matched, and cake_lpr printed `s VERIFIED UNSAT` on all 5. For (104, (2, -2)), CaDiCaL took 50.6 s, the proof had the recorded size, and cake_lpr took 9.6 s.
- An archived proof, `38_1_-3.lrat.zst`, decompressed to the recorded `proof_sha256`, and cake_lpr verified it.

## 5. How to re-run

The tools are CaDiCaL 3.1.0 and cake_lpr at commit 033aad5 (versions and sources: [the README](../README.md#tools)). Put them on PATH. The driver also takes them from the variables `CADICAL` and `CAKE_LPR`.

One case, from the folder `lean/`:

```sh
.lake/build/bin/emit one 104 2 -2 c.cnf
cadical -q --lrat c.cnf c.lrat           # exit code 20
cake_lpr c.cnf c.lrat                    # s VERIFIED UNSAT
sha256sum c.cnf c.lrat                   # compare with cnf_sha256 and proof_sha256 in cert.tsv
```

An archived proof instead of CaDiCaL, after `emit one` has printed `c.cnf` for the same case:

```sh
zstd -d -f P_SX_SY.lrat.zst -o c.lrat   # -f replaces an older c.lrat
sha256sum c.lrat                       # equals proof_sha256 in cert.tsv
cake_lpr c.cnf c.lrat                  # s VERIFIED UNSAT
```

The archive (`evidence/proofs/`, 5.49 GB) is not in git, and a download link is not published yet.

All cases, from the `highway-104` folder:

```sh
python3 -I sat/cert_driver.py -j 14
```

- The paths are at the top of `cert_driver.py`. `ROOT` is the `highway-104` folder, found from the script's own place. The tools (`CAD`, `CAKE`) come from PATH, or from the variables `CADICAL` and `CAKE_LPR`. The work folder (`WORK`) is `sat/work`, or the variable `CERT_WORK`. The results (`RES`) go to `sat/results`, and the kept proofs (`EVID`) to `evidence/proofs`.
- For a fresh run, set `RES` to an empty folder. Otherwise the driver finds every case done and stops.
- The kept proofs need about 5.5 GB. To keep none, write `sha` into the file named by `KEEPFLAG`.
- Compare the new `cert.tsv` with ours: the columns `cnf_sha256`, `solver_status` and `cake_output` must match line for line (sort both by `P sx sy`). The times differ from run to run.

The record is tied to the code by the sha256 of each problem file. If anything that `certCNF` depends on changes, the files change, and the record no longer describes the code. Then re-run into a fresh results file and compare the sha256 values.

## 6. Negative controls

cake_lpr must reject a proof that does not fit the file.

| Test | Result |
|---|---|
| The CNF of (104, (0, -4)) with the proof of (104, (4, -4)) | Rejected: `clause not empty or singleton after reduction`. |
| The CNF of (104, (2, -2)) without its blocking clauses (`emit one 104 2 -2 F --noblock`, 155,471 clauses) with the proof of the blocked file | Rejected: `clause index unavailable: 155472`. CaDiCaL says SATISFIABLE on this file: it has the two classic words as solutions. |
| The CNF of (2, (1, -1)) with the proof of (38, (1, -3)) (29 Nov 2026) | Rejected: `clause index unavailable: 148`. Exit code 0. |

How cake_lpr reads DIMACS, probed during the statement audit:

| Input | cake_lpr |
|---|---|
| A literal 0 inside a line, such as `1 0 2 0` | `failed to parse line` |
| Clause count in the header different from the clauses | `incorrect number of clauses` |
| A variable above the header count | parse failure |
| A header count larger than the variables used | accepted |
| A blank line, or a clause split over two lines | parse failure |
| A line ` 0` (the empty clause) | `s VERIFIED UNSAT` with an empty proof |
| No clauses, empty proof | `c empty clause not derived at end of proof` |

`toDimacs` (`lean/AntHighway/Cnf.lean`) writes one clause per line, ended by ` 0`, under the header `p cnf <largest variable> <number of clauses>`. `emit` refuses to write a file with a literal 0 or a literal above the header count. So cake_lpr reads each printed file as exactly the Lean CNF.

## 7. Tests

The tests compare the Lean encoder (`encode` in `lean/AntHighway/Encode.lean`, files from `emit`) with `programs/core.py`, the second encoder of 22 Nov 2026 (class `Enc`, default options). Each side's variables are mapped to their meanings (`e m`, `u m`, `T r`, `X m a`, `Y m b`, `G a b slot k`), and clauses are compared as multisets.

| Test | What it checks | Result (29 Nov 2026) |
|---|---|---|
| `compare_core.py OUTDIR RESULTS [--jobs 12] [--emit-missing]` | Every one of the 12,753 cases: the emitted file and core.py's CNF, plus its blocking clauses for the two known words at (104, (2, -2)), are the same multiset of clauses up to renaming. Also the DIMACS header. | 12,753 of 12,753 equal; 651,648,651 clauses. A later re-run of the first 400 cases (periods 2 to 32): 400 equal. |
| `enum_models.py WORKDIR [P SX SY]` | All solutions of (104, (2, -2)) without blocking clauses, found one by one with Kissat. Expects exactly the two words of `Known.lean`. Each solution must equal the assignment its normal word induces, on all used variables, and its turn word must be a highway by the definition. Without a solver: the induced assignments of both known words satisfy every clause. | 2 solutions, the 2 known words; 0 mismatches on 31,082 used variables; then UNSAT. Kissat 167.3 s in total. |
| `compare_rules.py WORKDIR RESULTS [--maxlen 4] [--pmax 16] [--pairs RULE:P,...]` | Other rules, through `emit rule`: the same CNF as core.py up to renaming, every solution checked as above, and the same words as core.py's own search. | Rules of 1 to 4 letters, every even period up to 16, every shift: 2,100 of 2,100 ok. Rules with small highways (16 rules at period 18; LLLRRR and RRRLLL at 38; LLRRLRL and RRLLRLR at 42; LLLR and RRRL at 52): 1,206 of 1,206 ok, 24 solutions, all highways. |
| `timing_hard.py OUTDIR WORKDIR RESULTS` | CaDiCaL time on the 10 slowest cases of the 22 Nov sweep, Lean CNF against core.py's CNF, both sides at the same time. | All UNSAT. 360.5 s in total for the Lean files, 320.9 s for core.py's: the Lean files are slower by a factor of 1.12. |

- Run them with `python3 -I`. They add `programs/` to the import path themselves.
- They find `kissat` and `cadical` on PATH, or take them from the variables `KISSAT` and `CADICAL` (`tests/common.py`).
- `timing_hard.py` reads the 22 Nov sweep file, `research/sat2/results/sweep_RL.jsonl` in the evidence archive (`evidence/history/`, not in git, not yet published), or the file named by the variable `SWEEP_RL`.
