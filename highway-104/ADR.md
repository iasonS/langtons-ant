# Architecture decisions

Contents:

- ADR-001: Lean, Mathlib and cake_lpr
- ADR-002: The statements are frozen
- ADR-003: The Lean encoder numbers variables by formula, with gaps
- ADR-004: No `native_decide`
- ADR-005: CertFacts is a hypothesis, checked outside Lean
- ADR-006: The proofs are kept compressed, outside git
- ADR-007: Published inside langtons-ant, as a second proof
- ADR-008: The empty-grid link is a Lean theorem, on a bit-packed simulator
- ADR-009: Comment-only edits to the frozen files, and the empty-grid statement among them

## ADR-001: Lean, Mathlib and cake_lpr

- **Date:** 2026-11-29
- **Status:** Accepted

**Context.**
The runs of 22 Nov 2026 (`history/`) answered the question with two Python encoders, Kissat and drat-trim.
That answer rested on three things nobody had checked by machine: the argument on paper (`PROOF.md`), the Python code that builds the CNF, and the proof checker drat-trim.

**Decision.**
- State the ant and the three claims in Lean 4 (v4.36.0), with Mathlib (v4.36.0).
- Prove the whole reduction in Lean: highway, then normal word, then a solution of the CNF.
- Write the encoder in Lean too (`Encode.lean`). The CNF the proof talks about is then the CNF that is printed (`lean/Emit.lean`).
- Check the "no solution" answers with cake_lpr, an LRAT checker verified in CakeML, on proofs written by CaDiCaL 3.1.0.
- Keep the Python encoders as an independent cross-check (`sat/tests/`).

**Consequences.**
- The trust base is the Lean kernel, the Lean compiler and runtime that print the files, cake_lpr with its C wrapper, and the record in `sat/results/cert.tsv`.
- The SAT solver, the Python programs and `PROOF.md` leave the trust base.
- Mathlib is a large dependency. The first build of `emit` compiles Mathlib's C code. It stopped twice in our runs (once for lack of memory), and a second run finished it.

## ADR-002: The statements are frozen

- **Date:** 2026-11-29
- **Status:** Accepted. Edits that change no definition were checked without a new run: ADR-009.

**Context.**
In the skeleton, the claims were stated in `Main.lean`, after imports of every proof file.
A proof file could then change how a statement reads, for example through a new instance or coercion.
Several agents wrote proofs at the same time, so the definitions could also drift.

**Decision.**
- The three claims live in `Statements.lean`. It imports only `Defs.lean` (the ant) and `Known.lean` (the classic word).
- `Defs.lean`, `Normal.lean`, `Cnf.lean`, `Known.lean`, `Cert.lean` and `Statements.lean` say "THIS FILE IS FROZEN". Proofs elsewhere may add lemmas. They never change these definitions.
- `main_theorem` is stated with the names from `Statements.lean` and `Cert.lean`.

**Consequences.**
- A reader checks a few short files (the README lists them).
- The frozen files kept their sha256 from the skeleton to the finished proof. Those commits belong to the working folder where the proof was made, and this repository never received them (ADR-007). Here the proof arrived in one commit, 905cfb6. `Statements.lean` was added with the proof.
- Changing a frozen file needs a new entry here, and a new run of the whole check (`CLAUDE.md`), because the printed problems depend on `Cnf.lean`, `Normal.lean`, `Cert.lean` and `Known.lean`.

## ADR-003: The Lean encoder numbers variables by formula, with gaps

- **Date:** 2026-11-29
- **Status:** Accepted

**Context.**
`programs/core.py` numbers its variables 1, 2, 3, ... in the order it creates them.
That order depends on its loops and on which cells are in range.
A Lean proof about that numbering would have to replay the order of creation.

**Decision.**
With M = P/2, W = P + 1 and n colours, `encode` numbers each variable by a formula:

| Variable | Number |
|---|---|
| `e m` | m + 1 |
| `u m` | M + m + 1 |
| `T r` | P + r + 1 |
| `X m a` | 2P + 1 + m·W + (a + M) |
| `Y m b` | 2P + 1 + (M + 1)·W + m·W + (b + M) |
| `G z slot k` | 2P + 1 + 2(M + 1)·W + (((z.1 + M)·W + (z.2 + M))·W + slot)·n + k |

- The first three blocks are fixed in `Cnf.lean`, and they are core.py's numbers too. So the blocking clauses are the same on both sides.
- Numbers outside the ranges are never used: the numbering has gaps.
- `decode` inverts the numbering, and Lean proves that it does.
- The CNF is core.py's CNF up to the names of the variables and the order of the clauses. `sat/tests/compare_core.py` checked this on all 12,753 cases.

**Consequences.**
- Headers are large: up to 2,315,458 variables. At (104, (2, -2)) the header says 1,769,358, and 31,082 are used.
- CaDiCaL and cake_lpr accept a header larger than the variables used.
- On the 10 slowest cases, CaDiCaL took 1.12 times as long on the Lean files as on core.py's (`sat/tests/timing_hard.py`).
- Lean facts about variables become arithmetic.

## ADR-004: No `native_decide`

- **Date:** 2026-11-29
- **Status:** Accepted

**Context.**
Some facts are finite computations: the size of the case list, the first known word being a normal word, the turns the two known words read.
`native_decide` would run such computations as compiled code. In Lean 4.36, each use adds its own axiom (such as `t._native.native_decide.ax_1_1`), and that axiom is only as good as the compiler.

**Decision.**
- No `native_decide` anywhere. No `implemented_by` or `extern` in the proof.
- Every finite fact is checked by the kernel, with `decide +kernel`.
- `#print axioms main_theorem` must show only `propext`, `Classical.choice` and `Quot.sound`. So must `#print axioms rl_blank_classic` (ADR-008).

**Consequences.**
- Kernel computations must stay small. Example: for (N3) of a known word, the start picture `wB` is, as defined, a sum over 104 shifts of a count over the period, for each of the 104 times. `Classic.lean` rewrites it for the shift (2, -2) as one count over the period (`wB_diag`), and the kernel checks that form. `Classic.lean` builds in 5 to 6.5 s.
- The check before publishing is a `grep` plus `#print axioms` (`CLAUDE.md`).

## ADR-005: CertFacts is a hypothesis, checked outside Lean

- **Date:** 2026-11-29
- **Status:** Accepted

**Context.**
The 12,753 "no solution" answers need certificates. CaDiCaL's LRAT proofs total 12.20 GB; the largest is 333.7 MB.
Checking them inside Lean means either kernel evaluation over 12.2 GB of proofs, which we expected to be far too slow and did not try, or compiled evaluation, which ADR-004 excludes.

**Decision.**
- State the checked fact as a Lean proposition, `CertFacts` (`Cert.lean`), and make it the hypothesis of `main_theorem`.
- Check it outside Lean. `emit` prints each `certCNF P s` as DIMACS text. cake_lpr checks a CaDiCaL LRAT proof for each file. `sat/cert_driver.py` records the sha256 of each file and each proof in `sat/results/cert.tsv`.

**Consequences.**
- `main_theorem : (CertFacts → NoHighwayBelow104 ∧ Highway104IsClassic) ∧ ClassicExists`.
- The trust base gains the Lean compiler and runtime (they print the files), cake_lpr and its C wrapper, and the record in `cert.tsv`.
- The whole check takes about 15 min wall with 14 workers.
- Any change to what `certCNF` depends on makes the record stale. Then the check must be run again (`CLAUDE.md`).

## ADR-006: The proofs are kept compressed, outside git

- **Date:** 2026-11-29
- **Status:** Accepted

**Context.**
The 12,753 binary LRAT proofs take 12.20 GB, and the largest is 333.7 MB. With `zstd -19` they take 5.49 GB.
GitHub refuses files over 100 MB, and a repository of several GB is slow to clone.
CaDiCaL 3.1.0 gave byte-identical proofs on the 20 re-checked cases, so the proofs can be made again. Keeping them lets a reader check without running a solver.

**Decision.**
- Keep every proof as `evidence/proofs/<P>_<sx>_<sy>.lrat.zst` (`zstd -19`). `evidence/` is in `.gitignore`.
- Record each proof's sha256 and size in `cert.tsv`, and its compressed size in `proof_sizes.tsv`.
- Do not keep the problem files (14.6 GB). `emit` makes them again byte for byte, and their sha256 is in `cert.tsv`.

**Consequences.**
- The repository stays small: the largest tracked file is `cert.tsv` (2.5 MB).
- To check without CaDiCaL, a reader needs the archive (5.49 GB). Where to publish it is not decided yet. The README must give the link once it exists.

## ADR-007: Published inside langtons-ant, as a second proof

- **Date:** 2026-11-29
- **Status:** Accepted

**Context.**
The proof was made in a separate working folder, meant to become its own repository.
On 29 Nov 2026, imfinn published a Lean proof of the same theorem: release `shortest-highway-v0.1.0` of imfinn/langton-two-black.
Ours is independent, and it goes by another road. But it is not the first.

**Decision.**
- Publish the work inside iasonS/langtons-ant (the ant atlas app), as the folder `highway-104/`, on the owner's word (29 Nov 2026).
- Present it as a second, independent proof. Credit imfinn at the top of this folder's README and in the repository's README. Credit the earlier partial results, with links.
- Keep the repository lean. The proof archive (`evidence/proofs/`) and the raw files of the earlier runs (`evidence/history/`) stay outside git.
- Do not carry over the working folder's git history. The proof arrived here in one commit, 905cfb6.

**Consequences.**
- Paths in this folder are relative to `highway-104/`.
- A fresh clone can build the proof, print the 12,753 problems and solve them again. It cannot check the archived proofs, or read the raw files of the earlier runs, until the archive is published.
- The README makes no claim to be first.

## ADR-008: The empty-grid link is a Lean theorem, on a bit-packed simulator

- **Date:** 2026-11-29
- **Status:** Accepted. The statement and `blank` moved to `Statements.lean` (ADR-009).

**Context.**
The README ties `classicWord` to the classic highway by one fact: the ant on an empty grid reads that word from step 9,977 on.
Until now that fact was checked only by simulation.
`run` keeps the grid as a chain of `Function.update` closures, far too slow to evaluate for about 10,000 steps in the kernel.
`native_decide` is ruled out (ADR-004).

**Decision.**
- `Blank/Sim.lean`: `BitState` keeps the colours mod 2 as the bits of one natural number. Cell z is bit `Nat.pair (zig x) (zig y)`. A step flips one bit and reads one bit. `rel_run` proves that this simulator matches `run RL` at every step.
- `Blank/Check.lean`: one `decide +kernel` check (`kernel_check`): the letter at step 9,976, the place and heading at step 9,977, a bound on the grid number, and the next 2,141 letters.
- `Blank.lean`: `rl_blank_classic`. It takes the highway of the first known normal word (`Converse.isHighway_pathOf`), turns it by a half turn, starts it at time 43 of its period and moves it to (-15, -10). The lemma `follow` takes the real ant from the kernel's run onto that highway for ever.
- `Blank.lean` is not frozen. It holds both the statement and its proof. The statement uses only `blank`, defined there, and names from `Defs.lean` and `Known.lean`. `Check.lean` prints it.

**Consequences.**
- The empty-grid link is a theorem, with the axioms `propext`, `Classical.choice` and `Quot.sound` only. No claim in the README rests on a simulation any more.
- `Blank/Check.lean` took 4.0 s and 6.6 s in two builds. A full build of the project, Mathlib already built, took 22.3 s with these files (29 Nov 2026).
- This is not the first Lean proof of the link. Aether-254's `BlankHighway.lean` came earlier (23 Nov 2026, as listed in imfinn's literature report).

## ADR-009: Comment-only edits to the frozen files, and the empty-grid statement among them

- **Date:** 2026-11-29
- **Status:** Accepted. The owner saw the plan before the edits (comments in the frozen files, the empty-grid statement moved into `Statements.lean`). Merging pull request #4 is the owner's agreement that `CLAUDE.md` asks for.

**Context.**
- Some definitions and fields in the frozen files had no docstring. `Known.lean` held its five bit lists on lines of 339 to 672 characters, so the 104 letters of `classicWord` were hard to check by eye. `Cnf.lean`, `Encode.lean` and `Emit.lean` had lines over 100 characters too.
- The empty-grid theorem was stated in `Blank.lean`, next to its proof (ADR-008). It gave the place in the word as `(t + 7) mod 104`, and "no earlier step" as one fact: the letters at steps 9,976 and 10,080 differ.
- Main's three theorems repeated, unfolded, the three Props of `Statements.lean`.
- The same cleanup deleted two theorems from `Encode.lean` that nothing used (`prevSlot_succ`, `lastSlot_gap`).
- The rule in `CLAUDE.md` asks for a new cert run after any change to the files the printed problems depend on. A cert run checks the printed files. An edit that changes no Lean constant prints the same files.

**Decision.**
- In the frozen files, edit comments and whitespace only.
  - `Defs.lean`: docstrings for `Rule.turns` and the fields of `State`.
  - `Cnf.lean`: docstrings for `Clause` and `CNF`; `blockClause` wrapped.
  - `Known.lean`: docstrings for `classicWord` and the four known bit lists; 13 letters per line; the word in the header split into two lines of 52 letters.
- Wrap the long lines of `Encode.lean` and `Emit.lean` the same way. In `Emit.lean`, two error messages and the usage text are split by string gaps (`\` at the end of a line), which leave the strings unchanged.
- Add two definitions to `Statements.lean` and leave its three definitions unchanged:
  - `blank`, moved unchanged from `Blank.lean`;
  - `BlankEntersClassic`: the ant on the blank grid settles into a highway of period 104 and shift (-2, 2); from step 9,977 on it reads the letter at place `(t - 9977) mod 104`; and if from some step t₁ on it reads the classic word, started at any place, then t₁ ≥ 9,977.
- `Blank.lean` proves `rl_blank_classic : BlankEntersClassic`. The new statement says the same as the old one: given its second part, its third part holds exactly when the letters at steps 9,976 and 10,080 differ. A Lean check outside the library proved the two statements equivalent.
- Main's theorems take the Props as their types (`rl_no_highway_below_104 (hc : CertFacts) : NoHighwayBelow104`, and so on). `main_theorem` keeps its statement.
- Check these edits with the four checks below instead of a new cert run. Each shows that nothing `emit` prints has changed.
  1. Constants. A dump of every constant of `Defs`, `Normal`, `Cnf`, `Known`, `Cert`, `Encode`, `Statements` and `Emit` (kind, universe names, type and value, theorems included), made before and after the edits: the 533 constants are identical. The only additions are `blank`, its auxiliary `blank._proof_1`, and `BlankEntersClassic`.
  2. Compiled code. Of the 26 C files that Lean writes for the library and for `Emit`, only `Statements.c` and `Blank.c` changed, because `blank` moved from one to the other. The C files of `Defs`, `Normal`, `Cnf`, `Known`, `Cert`, `Encode` and `Emit` are byte-identical, so `lake build emit` linked no new `emit`.
  3. Printed files. `emit all -j 12` printed all 12,753 files again (122 s), and every sha256 equals its line in `sat/results/cert.tsv`. So do the variable and clause counts.
  4. The deleted theorems. A dump made before and after that deletion showed that the other 505 constants of these files kept their types, and every definition its value. Gone are only the two theorems, their auxiliary constants, and two equation lemmas of `prevSlot` that Lean had made for them.

**Consequences.**
- `Defs.lean`, `Cnf.lean`, `Known.lean` and `Statements.lean` have new sha256 (`CLAUDE.md`). `Normal.lean` and `Cert.lean` are unchanged.
- `sat/results/` stays as it is, because the printed files are the same.
- Every claim is stated in `Statements.lean`. `Check.lean` prints `rl_blank_classic : BlankEntersClassic`, and a reader no longer opens `Blank.lean` to check a statement.
- `Statements.lean` does not feed the SAT problems, so adding to it needs no cert run.
- For any edit that changes a constant, the rule in `CLAUDE.md` still asks for a full cert run.
