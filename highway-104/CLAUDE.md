# CLAUDE.md: highway-104

Contents: Layout · Versions · Commands · Frozen files · Rules · Local tools and files · Publishing

Lean proof that Langton's ant (rule RL) on a finite picture has no highway below period 104, and only the classic one at 104; and that the ant on an empty grid is on that highway from step 9,977 on.
A second, independent proof: imfinn published the same theorem first (ADR-007).
Public overview: `README.md`. Argument: `PROOF.md`. Decisions: `ADR.md`. All paths here are relative to `highway-104/`.

## Layout

| Path | Contents |
|---|---|
| `lean/AntHighway/` | Lean library. Frozen: `Defs`, `Normal`, `Cnf`, `Known`, `Cert`, `Statements`. Proofs: `Basic` (shared helpers), `Walks` (walk facts at times 2m, 2m+1), `Rotate`, `Record`, `NormalForm`, `Converse`, `Encode`, `EncodeSound` (+ `EncodeSound/`), `RealAnt`, `Classic` (facts about the classic word), `Sanity` (case-list lengths, `certFacts_iff`), `Main`. Empty grid: `Blank` (+ `Blank/Sim`, `Blank/Check`), proofs only, not frozen (ADR-008); its statement is in `Statements` (ADR-009). |
| `lean/AntHighway.lean` | Library root. Imports every file, `Blank` included. `lakefile.toml` also builds every module by its glob `AntHighway.*`. |
| `lean/Check.lean` | `#check` and `#print axioms` of `main_theorem` and `rl_blank_classic`. |
| `lean/Emit.lean` | `emit`: prints `toDimacs (certCNF P s)` for the cases of `certCases`. Imports only `Cert`. |
| `sat/cert_driver.py` | emit, CaDiCaL `--lrat`, cake_lpr, one line per case into `sat/results/cert.tsv`. |
| `sat/results/` | `cert.tsv`, `proof_sizes.tsv`, `SUMMARY.md`. The record of the check. |
| `sat/tests/` | Lean encoder against `programs/core.py`. See `sat/README.md`. |
| `programs/` | The 22 Nov encoders (`enc.py`, `core.py`) and `dfs/`. Not part of the proof. |
| `history/README.md` | The 22 Nov runs, summed up. Raw files: `evidence/history/`. |
| `evidence/` | Not in git (`.gitignore`), not published yet: `proofs/` and `history/`. |

## Versions

| Tool | Version |
|---|---|
| Lean | 4.36.0 (`lean/lean-toolchain`), Lake 5.0.0 |
| Mathlib | v4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (`lean/lake-manifest.json`) |
| CaDiCaL | 3.1.0 |
| cake_lpr | commit 033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2 (CakeML 665f9b2, HOL4 9783a49) |
| Kissat | 4.0.4 (tests, history) |
| Python | 3.14 |

## Commands

From `lean/`, with `export PATH=$HOME/.elan/bin:$PATH`:

```sh
lake build                                   # the proof; 22 to 36 s with Mathlib built
lake env lean Check.lean                     # both theorems: [propext, Classical.choice, Quot.sound]
lake build emit                              # the emitter; the first build compiles Mathlib's C code
                                             # and can stop for lack of memory: run it again
grep -rn --include='*.lean' -E 'native_decide|sorry|admit|implemented_by|extern' AntHighway Emit.lean
                                             # must print nothing
.lake/build/bin/emit all OUTDIR [FROM TO] [-j N]      # all 12,753 files OUTDIR/<P>_<sx>_<sy>.cnf
.lake/build/bin/emit one P SX SY FILE [--noblock]     # one case; --noblock: no blocking clauses
.lake/build/bin/emit list                             # i P sx sy of certCases
.lake/build/bin/emit rule RULE P SX SY FILE           # another rule, tests only
```

From `highway-104/`. Tools come from PATH, or from `CADICAL`, `CAKE_LPR` and `KISSAT`:

```sh
python3 -I sat/cert_driver.py -j 14                              # resumable; work folder sat/work or CERT_WORK
python3 -I sat/tests/compare_core.py OUTDIR RESULTS --jobs 12    # [--emit-missing] [--first I --last J]
python3 -I sat/tests/enum_models.py WORKDIR                      # all models of (104, 2, -2) without blocks
python3 -I sat/tests/compare_rules.py WORKDIR RESULTS            # [--maxlen 4] [--pmax 16] [--pairs RULE:P,...]
python3 -I sat/tests/timing_hard.py OUTDIR WORKDIR RESULTS       # sweep file: SWEEP_RL, or the one in evidence/history/
```

## Frozen files

They fix what is claimed (`Defs`, `Known`, `Statements`) and what is assumed (`Cert`, with `Cnf` and `Normal`). The printed problems depend on `Defs`, `Normal`, `Cnf`, `Known` and `Cert`. Why: ADR-002. The comment-only edits and the empty-grid statement of 29 Nov 2026: ADR-009. Their sha256, recomputed on 29 Nov 2026 after ADR-009 (check from `lean/AntHighway/` with `sha256sum -c`):

```
1724c97b17b9cb0878c6a4f18b932db0c1974c0642fc17b6fc66a4fe7e6f7ea4  Defs.lean
42599d4c1daddba20b57942b991b8c2f9e0b34c995c0de3481e246b2500ba45b  Normal.lean
4b7f1cd96568085c93b8ceaaad6431824db34f4898f251bacf630cc29c7efe3c  Cnf.lean
5934e4d785cf50ffda5e856cbc91b50aa8d256ef303125c6e99f9611484a9fe9  Known.lean
7d255f26633ad2129ab86bb0a2598de7522c49922db1b9a10829cc39ac1d8ca9  Cert.lean
d07844c75ed905b23923c08e6d634cba09b8bf8292e5cef8704b3ca9585aa1c2  Statements.lean
```

`Statements.lean` also holds `blank` and `BlankEntersClassic`, the statement of `rl_blank_classic`. `Blank.lean` is not frozen: it holds only the proof (ADR-008, ADR-009).

## Rules

- No `native_decide`, no `sorry`, no `implemented_by` or `extern` in the proof. Finite facts use `decide +kernel` (ADR-004).
- Never edit a frozen file. If one must change: the owner agrees first, a new ADR entry, then the full re-check below. The edits of 29 Nov 2026 to the frozen files, `Encode` and `Emit` (comments and whitespace; two unused theorems deleted from `Encode`; `blank` and `BlankEntersClassic` added to `Statements`) changed no existing definition; ADR-009 says how that was checked instead of a new cert run.
- After any change to `Encode.lean`, `Cert.lean` or `Known.lean` (or to `Cnf`, `Normal`, `Defs`, `Emit`): rebuild `emit`, run the cert driver into a fresh, empty results folder, check 12,753 of 12,753 `s VERIFIED UNSAT`, and re-check every sha256 against freshly emitted files. Only then replace `sat/results/` and the numbers in `README.md`, `sat/README.md` and `SUMMARY.md`.
- `blank` and `BlankEntersClassic` are frozen with `Statements.lean`. A change to them, or to the type of `rl_blank_classic` or `main_theorem`, updates the README (the statements and the expected output of `Check.lean`) and the table at the top of `PROOF.md`.
- cake_lpr exits 0 even on failure. Success is only the stdout line `s VERIFIED UNSAT`.
- Numbers in the docs come from measured runs (`cert.tsv`, `SUMMARY.md`, logs), never from memory.
- A change to architecture, commands or versions updates this file in the same commit. A decision goes into `ADR.md`. Keep the table at the top of `PROOF.md` in step with the Lean names.
- Python: run with `python3 -I` (`-B` too, to leave no `__pycache__`).

## Local tools and files

- `~/tools/sat/`: `cadical`, `kissat`, `cake_lpr`, `drat-trim`, `VERSIONS.txt`, and `cake_lpr-src/` (check with `sha256sum -c cake_lpr.sha256`). Not on PATH: pass them by `CADICAL`, `CAKE_LPR`, `KISSAT`.
- `~/.elan/bin`: `lean`, `lake`.
- `evidence/proofs/<P>_<sx>_<sy>.lrat.zst`: all 12,753 proofs, `zstd -19`, 5.49 GB. Not in git (ADR-006).
- `evidence/history/`: raw files of the 22 Nov runs (`research/`, `lib/ant.js`), with `MANIFEST.sha256`. Not in git.
- Scratch files stay out of git: the driver's `sat/work/`, core.py's `programs/tmp/` and the `dfs` binary are in `.gitignore`. Other work folders go outside the repository.
- Shell on this machine: plain `ls` is redefined in the shell profile and can hang; use `/usr/bin/ls` with `timeout 10`. Use `rm` only with literal absolute paths. Never `pkill -f` a pattern that occurs in your own command line.

## Publishing

- This folder is public, in the repository iasonS/langtons-ant. Every change goes through a feature branch and a pull request; never push to `main` directly.
- The README says plainly that this is a second, independent proof, and that imfinn's came first. No claim to be first.
- Name no GitHub account, repository or project except this repository and cited published work.
- No email addresses. Commits use the no-reply address already set in the local git config (`git config --local user.email`).
- No absolute paths and no user names. Write paths relative to this folder, or `~/tools/sat` for the local tools.
- Do not push, add remotes or commit unless the owner, or the workflow that runs you, says so.
- No `Co-Authored-By` or AI attribution lines in commits. The README says how the work was made.
