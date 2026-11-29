# No highway shorter than 104

**Started on any finite picture, Langton's ant never settles into a highway with a period shorter than 104 steps.
At period 104 there is only one: the classic highway.**

This folder holds a proof. Lean 4 checks the argument.
A verified checker, cake_lpr, checks the 12,753 SAT problems the argument leaves.
Lean also proves that the ant on an empty grid is on this highway from step 9,977 on.

> [!IMPORTANT]
> **Not the first proof.** imfinn published a Lean proof of the same theorem on 29 November 2026:
> [langton-two-black, release shortest-highway-v0.1.0](https://github.com/imfinn/langton-two-black/releases/tag/shortest-highway-v0.1.0).
> This folder is a second, independent proof by a different road:
> Lean proves the reduction, and a verified SAT-proof checker settles the cases.
> imfinn's [literature report](https://github.com/imfinn/langton-two-black/blob/4caa3b50cad72aeca8d39ed7b7b0dfca1650a6d0/shortest_highway/LITERATURE.md)
> lists the earlier partial results.

## Contents

1. [The result](#the-result)
2. [Status](#status)
3. [The statement in Lean](#the-statement-in-lean)
4. [How the proof works](#how-the-proof-works)
5. [What you have to trust and what you do not](#what-you-have-to-trust-and-what-you-do-not)
6. [Check it yourself](#check-it-yourself)
7. [What is new and what was known](#what-is-new-and-what-was-known)
8. [Limits](#limits)
9. [How it was made](#how-it-was-made)
10. [Folder layout](#folder-layout)
11. [License](#license)

## The result

Take Langton's ant with the classic rule.
On a white cell it turns right, on a black cell it turns left.
Then it flips the cell and steps forward.
Start it on any finite picture of black cells, on any cell, facing any way.

1. It never settles into a highway whose period is shorter than 104 steps.
2. If it settles into a highway of period 104, that highway is the classic one:
   from some step on, the ant's turns are the 104 turns of the classic word, repeated,
   started at some place in the word.
3. The classic highway exists: some finite picture starts it.

A highway of period P: from some step on, the motion repeats every P steps,
moved each time by the same non-zero offset.

The classic word is a fixed list of 104 turns (`classicWord`, below).
It is what the ant on an empty grid reads from step 9,977 on.

Lean proves 1 and 2 from one assumption, CertFacts:
that 12,753 SAT problems, printed by the Lean code itself, have no solution.
cake_lpr, a proof checker that is itself formally verified (in CakeML),
checked a proof of "no solution" for each of the 12,753 problems.
Lean proves 3 with no assumption.
Lean also proves, with no assumption, that the ant on an empty grid reads the classic word
from step 9,977 on, and from no earlier step (`rl_blank_classic`).

imfinn proved the same theorem in Lean first, by a different method.
It was published on 29 November 2026. Our proof is independent.
See [What is new and what was known](#what-is-new-and-what-was-known).

## Status

Theorem, machine-checked.

| Part | Checked by | Result |
|---|---|---|
| `main_theorem` in `lean/AntHighway/Main.lean`: the whole argument | Lean 4.36.0 kernel, with Mathlib | Proved. Axioms: `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, no `native_decide`. |
| CertFacts: the 12,753 printed SAT problems have no solution | cake_lpr, on LRAT proofs written by CaDiCaL 3.1.0 | 12,753 of 12,753: `s VERIFIED UNSAT` |
| `rl_blank_classic` in `lean/AntHighway/Blank.lean`: the empty-grid ant reads the classic word from step 9,977 on | Lean 4.36.0 kernel, with Mathlib | Proved. The same three axioms. No `native_decide`. No outside checker. |

You trust: the Lean kernel; the Lean compiler and runtime that printed the problem files;
cake_lpr and its C wrapper; the record that ties each checked file to the code
(the sha256 of every file, in [`sat/results/cert.tsv`](sat/results/cert.tsv)).

## The statement in Lean

The claims are stated in [`lean/AntHighway/Statements.lean`](lean/AntHighway/Statements.lean):
the three parts of the theorem, and the empty-grid theorem.
That file imports only the definitions (`Defs.lean`) and the classic word
(`Known.lean`, which imports `Normal.lean`).
None of these adds a notation or an instance.
So nothing proved elsewhere can change what the claims mean.

```lean
def NoHighwayBelow104 : Prop :=
  ∀ σ : State, FinitePicture σ → ∀ (P : ℕ) (s : Cell), EventuallyHighway RL σ P s → 104 ≤ P

def Highway104IsClassic : Prop :=
  ∀ σ : State, FinitePicture σ → ∀ s : Cell, EventuallyHighway RL σ 104 s →
    ∃ t₁ j : ℕ, ∀ t : ℕ, t₁ ≤ t → turnAt RL σ t = classicWord.getD ((t + j) % 104) false

def ClassicExists : Prop :=
  ∃ σ : State, FinitePicture σ ∧ EventuallyHighway RL σ 104 (2, -2) ∧
    ∃ j : ℕ, ∀ t : ℕ, turnAt RL σ t = classicWord.getD ((t + j) % 104) false

def blank : State := { grid := fun _ => 0, pos := (0, 0), head := 0 }

def BlankEntersClassic : Prop :=
  EventuallyHighway RL blank 104 (-2, 2) ∧
    (∀ t : ℕ, 9977 ≤ t → turnAt RL blank t = classicWord.getD ((t - 9977) % 104) false) ∧
    ∀ t₁ j : ℕ, (∀ t : ℕ, t₁ ≤ t → turnAt RL blank t = classicWord.getD ((t + j) % 104) false) →
      9977 ≤ t₁
```

[`lean/AntHighway/Main.lean`](lean/AntHighway/Main.lean) proves:

```lean
theorem main_theorem :
    (CertFacts → NoHighwayBelow104 ∧ Highway104IsClassic) ∧ ClassicExists
```

CertFacts is defined in [`lean/AntHighway/Cert.lean`](lean/AntHighway/Cert.lean).
It says that `certCNF P s` has no satisfying assignment,
for each of the 12,753 cases (P, s) in the list `certCases` (Lean: `certFacts_iff` in `Sanity.lean`).

[`lean/AntHighway/Blank.lean`](lean/AntHighway/Blank.lean) proves the empty-grid theorem:

```lean
theorem rl_blank_classic : BlankEntersClassic
```

In words: on the empty grid, the ant starts at (0, 0) heading up.
It settles into a highway of period 104 and shift (-2, 2).
From step 9,977 on, it reads the classic word from its first letter: at step t it reads place (t - 9977) mod 104.
No earlier step works: if from some step t₁ on the ant reads the classic word, started at any place, then t₁ is at least 9,977.
Lean proves that last part from the turns at steps 9,976 and 10,080, which differ.

The names, in plain words:

| Name | File | Meaning |
|---|---|---|
| `State` | `Defs.lean` | The colour of every cell (a natural number), the cell the ant is on, and the way it faces. |
| `step RL σ` | `Defs.lean` | One step. Read the colour under the ant. Turn by the letter of that colour. Add one to the colour of the cell. Move one cell forward. |
| `run RL σ t` | `Defs.lean` | The state after t steps. `run RL σ 0` is σ itself. |
| `turnAt RL σ t` | `Defs.lean` | The letter the ant reads at step t. `true` is R. |
| `FinitePicture σ` | `Defs.lean` | Only finitely many cells have a colour other than 0. The start cell and the start heading are free. |
| `EventuallyHighway RL σ P s` | `Defs.lean` | P > 0, s ≠ (0, 0), and from some step t₀ on, P steps later the ant stands s further on and faces the same way. |
| `RL` | `Defs.lean` | The classic rule. Colour 0 (white) turns R. Colour 1 (black) turns L. Lean: `rl_turnR` in `Classic.lean`, R on every even colour and L on every odd one. |
| `classicWord` | `Known.lean` | A fixed list of 104 letters: `LRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRLLR`. Lean: `classicWord_eq_string` in `Classic.lean` checks the list against this string. |
| `blank` | `Statements.lean` | The empty grid: every colour 0, the ant at (0, 0), heading 0 (up). |

The conventions:

| Item | Convention |
|---|---|
| Axes | x grows to the right. y grows down, as on a screen. |
| Headings | 0 is up, (0, -1). 1 is right, 2 is down, 3 is left. |
| R and L | R is a quarter turn clockwise on screen (heading + 1). L is the other way (heading - 1). |
| Colours | Natural numbers, read modulo the number of letters. With two letters, "add one" is the same as "flip white and black". |
| Steps | Step 0 is the first step. "From step 9,977 on" means after 9,977 steps. |

Two notes.
The empty-grid ant, started heading up, moves by (-2, 2) every 104 steps from step 9,977 on.
`ClassicExists` uses the shift (2, -2): the same highway, turned by a half turn.

Equal turns mean the same path, up to a turn and a move of the plane.
So item 2 also says that the path is the classic highway's path, turned and moved.

## How the proof works

The argument is written out in [PROOF.md](PROOF.md). Lean follows it.
The table at the top of PROOF.md says where, and where Lean takes a different step.

1. **From a real ant to an ideal highway.** Once the motion repeats, the ant eventually leaves the old picture and its own early path behind. From then on, the colour under it is the number of its earlier visits in the repeating motion. So it follows an ideal highway on blank ground. PROOF.md §0 and §9. Lean: `highway_of_eventually` in `RealAnt.lean`.
2. **Even periods, then rotate the plane.** Every step turns, so moves alternate between horizontal and vertical. So the period is even and the shift is small. A quarter turn of the plane keeps the rule and the turns. So the shift can be put in one quadrant: x ≥ 0, y < 0. That leaves 12,051 cases (period, shift) below period 104, and 702 at period 104. PROOF.md §1 to §3. Lean: `Basic.lean`, `Rotate.lean`, the case list in `Normal.lean`.
3. **Start the period at a height record.** Pick a time when the ant is higher than at every earlier time. It arrived there moving up, and every earlier cell of its path is lower. PROOF.md §4. Lean: `IsHighway.exists_record` in `Record.lean`.
4. **A period becomes two bit strings.** From the record on, even moves are horizontal and odd moves are vertical. Bit e(m) says that move 2m goes right. Bit u(m) says that move 2m+1 goes up. The turns, and the picture at the start of the period, follow from the bits. Bits that fit are a "normal word". PROOF.md §5 and §6. Lean: `IsNormalWord` in `Normal.lean`, `IsHighway.normalWord` in `NormalForm.lean`.
5. **The SAT encoding.** For each case, `encode` builds a CNF. Its variables are the bits, the turns, the coordinates and the colours. Lean proves that every normal word, with each variable set to its meaning, satisfies every clause. So "no solution" means "no highway" for that case. Lean proves only this direction; the converse (every solution is a normal word, PROOF.md Theorem B) is not needed. PROOF.md §7. Lean: `encode` in `Encode.lean`, `encode_satisfiable` in `EncodeSound.lean`.
6. **Period 104.** The case (104, (2, -2)) has two known normal words, one per height record of the classic highway (`Known.lean`). Its printed problem adds two clauses that forbid them, and that problem has no solution. So every normal word of that case is one of the two. The other 701 cases at period 104 have no solution at all. Lean computes that both words read as `classicWord`, started at places 61 and 71. So every highway of period 104 reads `classicWord`. Lean: `rl_highway_104_is_classic` in `Main.lean`, `known_tau` in `Classic.lean`.
7. **Existence.** A normal word gives an ideal highway. An ideal highway is followed by a real ant from a finite picture: the visits of all earlier periods, kept only on the cells the ant will visit again. There are finitely many. Lean checks that the first known word is a normal word, by kernel computation. PROOF.md §5 and §9. Lean: `highway_of_normalWord` in `Converse.lean`, `run_of_highway` in `RealAnt.lean`, `known_normal` in `Classic.lean`, `rl_classic_exists` in `Main.lean`.
8. **cake_lpr.** The Lean program `emit` (`lean/Emit.lean`) prints each `certCNF P s` as a DIMACS file. CaDiCaL wrote an LRAT proof of "no solution" for each file. cake_lpr checked all 12,753 proofs. CertFacts is the Lean statement of that result. Details: [sat/README.md](sat/README.md).
9. **The empty grid.** `run` keeps the grid as a chain of function updates, too slow for the kernel over 10,000 steps. `Blank/Sim.lean` keeps the colours mod 2 as the bits of one natural number, and proves that this simulator matches `run` at every step. `Blank/Check.lean` runs it in the kernel (`decide +kernel`). At step 9,977 the ant is at (-15, -10), heading left. Every black cell is on a bit below 3,461. The next 2,141 letters are the classic word. `Blank.lean` puts the highway of item 7 there, turned by a half turn. For 2,141 steps, the kernel's run shows that the ant reads the highway's letters. After that, the highway is at y ≥ 31. Those cells were all white at step 9,977, and the ideal highway, followed back before that step, stays at y ≤ -4, so it has no earlier visits there either. So the real ant reads the same letters as the highway, for ever. Lean: `rl_blank_classic` in `Blank.lean`.

## What you have to trust and what you do not

You have to trust:

| What | Its role |
|---|---|
| The Lean 4 kernel (v4.36.0) and the axioms `propext`, `Classical.choice`, `Quot.sound` | It checks every step of this project's proof. Mathlib was checked when its files were built. `lake exe cache get` downloads those files and does not check them again. To check Mathlib too, build it from source. |
| The Lean compiler and runtime | They ran `emit`, which printed the 12,753 problem files from the same `certCNF` that CertFacts names. |
| cake_lpr (commit 033aad5) and its C wrapper `basis_ffi.c` | It checked that each file has no solution. Its correctness proof (HOL4 and the CakeML compiler) covers its machine code. The C wrapper, which reads files and the command line, is not verified. |
| The bookkeeping that ties checked files to the code | `sat/cert_driver.py` ran emit, CaDiCaL and cake_lpr, case by case, and wrote `sat/results/cert.tsv`: the sha256 and size of every problem file and every proof, and cake_lpr's output. You trust that record, or you re-make it ([Check it yourself](#check-it-yourself)). |

The empty-grid theorem needs only the first row: the kernel runs the simulator itself.

You do not have to trust:

| What | Why not |
|---|---|
| The SAT solver (CaDiCaL) | Its proofs are checked by cake_lpr. |
| The Python programs (`programs/`, `sat/tests/`) | They cross-check. Lean and cake_lpr decide. |
| PROOF.md | Lean proves the parts the theorem needs. The table at the top of PROOF.md lists them. |
| The AI that wrote all of this | Lean checks the proof. You check the statement. |

To check the statement, read these files. They are short.

| File | Lines | What it fixes |
|---|---|---|
| [`lean/AntHighway/Defs.lean`](lean/AntHighway/Defs.lean) | 109 | The ant: cells, headings, rules, `State`, `step`, `run`, `turnAt`, `FinitePicture`, `EventuallyHighway`. |
| [`lean/AntHighway/Known.lean`](lean/AntHighway/Known.lean) | 63 | `classicWord`, a list of 104 letters. |
| [`lean/AntHighway/Statements.lean`](lean/AntHighway/Statements.lean) | 52 | The three claims of the theorem, and `blank` and the empty-grid claim. |
| [`lean/AntHighway/Cert.lean`](lean/AntHighway/Cert.lean) | 28 | The assumption CertFacts. |
| [`lean/AntHighway/Cnf.lean`](lean/AntHighway/Cnf.lean) | 54 | What "has no solution" means, and how a CNF is printed. |
| [`lean/Emit.lean`](lean/Emit.lean) | 138 | The program that printed the files that cake_lpr checked. |

You do not need to read `Encode.lean` or the case list. If either were wrong, the Lean proof would fail, or cake_lpr would reject a proof.

## Check it yourself

### Tools

| Tool | Version | Source |
|---|---|---|
| Lean | 4.36.0 (`lean/lean-toolchain`) | install with elan: https://github.com/leanprover/elan |
| Mathlib | tag v4.36.0, commit fc4f59e5 (`lean/lake-manifest.json`) | fetched by `lake` |
| CaDiCaL | 3.1.0 (tag `rel-3.1.0`) | https://github.com/arminbiere/cadical |
| cake_lpr | commit 033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2 (1 Nov 2026), built from CakeML 665f9b2 and HOL4 9783a49 | https://github.com/tanyongkiam/cake_lpr: check its files with `sha256sum -c cake_lpr.sha256`, then `make` |
| zstd | 1.5.7 | the archived proofs: command 5 reads them, and the driver (command 4) writes them |
| Python | 3.14 | the driver and the tests |
| Kissat | 4.0.4 (tag `rel-4.0.4`) | only the tests and the earlier runs |

Commands 3 and 5 call `cadical` and `cake_lpr` by name: put them on your PATH.
The Python programs also find the tools on PATH, or take their paths from the variables `CADICAL`, `CAKE_LPR` and `KISSAT`.

Command 1 starts in this folder and enters `lean/`. Commands 2, 3 and 5 run in `lean/` too. Command 4 runs in this folder.

### 1. Build the proof and print its axioms

```sh
cd lean
lake exe cache get          # download Mathlib's built files
lake build
lake env lean Check.lean    # prints both theorems and their axioms
grep -rn native_decide AntHighway Emit.lean    # prints nothing
```

Expected output of `lake env lean Check.lean`:

```
main_theorem : (CertFacts → NoHighwayBelow104 ∧ Highway104IsClassic) ∧ ClassicExists
'AntHighway.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
rl_blank_classic : BlankEntersClassic
'AntHighway.rl_blank_classic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lake build` prints one warning, twice: `Defs.lean` imports `Mathlib` and Lake suggests Lean's new module system ("consider adding `module`"). It is advice about how files are loaded, not a problem in the proof.

### 2. Print the 12,753 problems and compare them with the record

```sh
lake build emit                          # the first time, this also compiles Mathlib's C code (minutes)
OUT=$HOME/ant104-cnf                     # needs 15 GB free
.lake/build/bin/emit all "$OUT" -j 12 > "$OUT.tsv"
awk -F'\t' 'NR > 1 { print $6 "  " $1 "_" $2 "_" $3 ".cnf" }' ../sat/results/cert.tsv > "$OUT/SHA256SUMS"
(cd "$OUT" && sha256sum -c --quiet SHA256SUMS && echo "all 12,753 files equal")
```

The first `lake build emit` compiles over 9,000 C files of Mathlib.
In two of our builds, it stopped on the first try.
One stopped with "resource exhausted (error code: 12, not enough memory)", on a PC with 31 GiB.
Running `lake build emit` again finished both.

### 3. Solve and check one problem

The hardest case is period 104, shift (2, -2):

```sh
.lake/build/bin/emit one 104 2 -2 c.cnf
cadical -q --lrat c.cnf c.lrat           # exit code 20 means UNSAT
cake_lpr c.cnf c.lrat                    # prints: s VERIFIED UNSAT
```

cake_lpr exits with code 0 even when a check fails. Read its output: only the line `s VERIFIED UNSAT` means success.

### 4. Re-run all of it

From this folder:

```sh
python3 -I sat/cert_driver.py -j 14
```

The driver finds this folder from its own place.
It takes CaDiCaL and cake_lpr from PATH, or from the variables `CADICAL` and `CAKE_LPR`.
Its work folder is `sat/work`, or the folder in the variable `CERT_WORK`.
It writes to `sat/results/` and compresses every proof with `zstd -19` into `evidence/proofs/` (without zstd it keeps none).
It runs each tool under `nice` and `prlimit` (util-linux).
It skips every case already in `sat/results/cert.tsv`.
So for a fresh run, set `RES` at the top of the file to an empty folder.
Then compare the new `cert.tsv` with ours. See [sat/README.md](sat/README.md).

### 5. Check the archived proofs instead of solving

The 12,753 proofs are kept outside git, compressed with `zstd -19` (5.49 GB).
A download link is not published yet, so a fresh clone cannot run this check.
With a proof file, in `lean/` after command 3 (which printed `c.cnf`):

```sh
zstd -d -f 104_2_-2.lrat.zst -o c.lrat   # -f replaces the c.lrat of command 3
sha256sum c.lrat                         # equals proof_sha256 in sat/results/cert.tsv
cake_lpr c.cnf c.lrat                    # prints: s VERIFIED UNSAT
```

For another case, print its problem first: `.lake/build/bin/emit one P SX SY c.cnf`.

### Measured times and sizes

All on one PC: Intel Core i9-12900K (24 threads), 31 GiB RAM, Linux.

| Step | Time or size | Source |
|---|---|---|
| `lean/.lake` after `lake exe cache get`, then after `lake build emit` | 7.3 GiB, then 8.1 GiB | a fresh clone, 29 Nov |
| `lake build` of this project, Mathlib already built | 23.1 s, 23.2 s and 24.0 s wall in three clean builds after the cleanup (earlier trees: 22.3 s, 24.6 s and 36.0 s) | build logs, 29 Nov |
| `lake env lean Check.lean` (command 1) | about 2 s; 12.5 s the first time | our runs, 29 Nov |
| `emit all -j 12` | about 2 min 10 s wall, about 1,300 s CPU | encoder log |
| `emit all`, one thread | 17 min 33 s | encoder log |
| All 12,753 problem files | 14.6 GB, 651,648,651 clauses | `cert.tsv` |
| CaDiCaL, all cases | 4,130.5 s in total; slowest case 80.6 s | `SUMMARY.md` |
| cake_lpr, all cases | 1,426.3 s in total; slowest case 19.5 s | `SUMMARY.md` |
| Full run, 14 workers | about 15 min wall | `SUMMARY.md` |
| LRAT proofs (binary) | 12.20 GB in total; largest 333.7 MB, case (104, (2, -2)) | `SUMMARY.md` |
| Proofs compressed (`zstd -19`) | 5.49 GB | `SUMMARY.md` |
| Case (104, (2, -2)) alone: emit, CaDiCaL, cake_lpr | 0.12 to 0.14 s; 44 to 51 s; 8.2 to 9.8 s | four runs, 29 Nov |
| Case (100, (2, -2)) alone: CaDiCaL, cake_lpr | 32 to 35 s; 6.0 to 6.9 s | two runs, 29 Nov |

`SUMMARY.md` is [`sat/results/SUMMARY.md`](sat/results/SUMMARY.md).
cake_lpr reserves its heap and stack when it starts.
Under an address-space limit of 8 GiB it does not start, on any case.
9 GiB was enough for every case we tried, (104, (2, -2)) included.
The run allowed 16 GiB.

## What is new and what was known

### The same theorem, published first

imfinn, *Kernel-checked shortest highway v0.1.0*,
release [`shortest-highway-v0.1.0`](https://github.com/imfinn/langton-two-black/releases/tag/shortest-highway-v0.1.0)
of https://github.com/imfinn/langton-two-black,
published 29 November 2026 at 00:57 UTC (commit 4caa3b5, Lean 4.36.0).

- Its statement has three parts, like ours: a seed of 14 black cells translates every 104 steps (`Highway.Attainable 104`); every translating period of every finite seed is at least 104; and at period 104, the positions and headings from the onset agree with one phase of the standard highway, after a fixed rotation by quarter turns and a fixed move of the plane.
- Its main theorem is `Highway.standard_highway_is_shortest`. Two corollaries state the bound and the equality case: `Highway.translating_period_ge_104` and `Highway.standard_from_of_period_104`. Their axioms are `propext`, `Classical.choice` and `Quot.sound`.
- Its method is different: a census of 1,986,469 boundary states, with 205,594 terminal words, checked by Lean's kernel. Its complete check took 4 h 24 min on its author's machine. It builds on Aether-254's Lean formalisation (below).
- It also proves in Lean that the ant on an empty grid ends on the standard highway (`Highway.blankStart_standard`, which uses Aether-254's `LangtonsAnt.blank_standard`).

Ours is a second proof of the same theorem. It is independent of imfinn's, and it goes by another road. It is not the first.

We found imfinn's release on 29 November 2026, after our proof of `main_theorem` was complete.
To compare, we then read its README, its theorem statement (`Audit.txt`), its literature report and two of its Lean files (`PhysicalScope.lean`, `KernelSAT.lean`).
Its statement matches ours. Its `Translates`, with the onset given, is our `EventuallyHighway`, with the onset left open.
Ours speaks of turns from some step on, theirs of positions and headings from the onset.
Once the motion repeats, these say the same.
Its check needs less trust: Lean's kernel checks all of it, with no outside checker.
Ours leaves CertFacts to cake_lpr.
Neither result says which pictures lead to the highway.

### Earlier partial results

- **Aether-254**, [langtonsant](https://github.com/Aether-254/langtonsant) (Lean 4.36), snapshot of 23 November 2026 (commit 67bb5d4). As listed in imfinn's literature report: Lean proofs that the ant on an empty grid enters the classic highway, and that its word has least period 104 (`BlankHighway.lean`); that a finite picture of 23 black cells starts the classic highway at step 0 (`StandardHighway.lean`); of Hao Ke's Theorem D.1 (`UnitDiagonal.lean`); and of no highway with a period up to 13, by kernel computation (up to 37 with native computation).
- **Hao Ke**, [langtons-ant-core](https://github.com/kehao95/langtons-ant-core) and Zenodo. As listed in imfinn's literature report:
  - Theorem D.1 (proved 16 October 2026; the 26 October version is archived as [doi:10.5281/zenodo.23675970](https://doi.org/10.5281/zenodo.23675970)): for every finite picture and every period, no highway moves by one cell in each coordinate per period.
  - Theorem 1.2: the classic word, up to phase, under extra hypotheses: shift (2, -2), a net growth of 12 black cells per period, a width of ten across the highway, and a parity condition on the wake.
- **Atharva Jillhewar**, *Finite-Support Periodic Highways of Langton's Ant: Necessary Conditions, Transverse Exclusions, and Exact Search*, version v1.3, Zenodo, 31 July 2026, [doi:10.5281/zenodo.21716510](https://doi.org/10.5281/zenodo.21716510). Code: https://github.com/Atharva12456/langtons-ant-highway.
  - It proves, by exact search, that no finite-support highway with non-zero drift has a period of 48 or less.
  - It leaves periods 50 to 102 open, and does not prove that the period-104 highway is unique.
  - Its Lean files cover selected algebraic parts, not the whole argument.
  - As listed in imfinn's literature report, a later supplementary report ([October 2026](https://github.com/Atharva12456/langtons-ant-supplementary-materials)) keeps the bound 48 for all highways, and rules out every even period from 50 to 60 at a net growth of eight black cells per period.
- **CrazyDubya**, *langtons_highway: SAT catalogue of every highway up to period 104*, [pull request 17](https://github.com/CrazyDubya/projects/pull/17) of CrazyDubya/projects, merged 20 September 2026.
  - It finds exactly one highway, the classic one, over every even period up to 104 and every drift, for footprints that fit a 9×9 box.
  - Without the box it reaches period 50, with drift |d|₁ ≤ 6.
  - It checks each solution it finds by replaying the ant.
  - It is not a proof. Its "no solution" answers are not proof-checked.

### Classic references

1. C. G. Langton, "Studying artificial life with cellular automata", *Physica D* 22(1–3):120–149, 1986. doi:10.1016/0167-2789(86)90237-X. The ant itself.
2. L. A. Bunimovich, S. E. Troubetzkoy, "Recurrence properties of Lorentz lattice gas cellular automata", *J. Stat. Phys.* 67(1–2):289–302, 1992. doi:10.1007/BF01049035. The ant's path is never bounded.
3. D. Gale, "The Industrious Ant", in the column Mathematical Entertainments, *Math. Intelligencer* 15(2):54–58, 1993. doi:10.1007/BF03024194. As listed in imfinn's literature report: it gives the 104-step highway, which moves two cells diagonally each period, and credits Jim Propp with calling attention to it and naming it the highway.
4. D. Gale, J. Propp, S. Sutherland, S. Troubetzkoy, "Further travels with my ant", *Math. Intelligencer* 17(3):48–56, 1995. arXiv:math/9501233. Reprinted in D. Gale, *Tracking the Automatic Ant*, Springer, 1998, chapter 18. Rules with more letters: when every run of equal letters in the rule (read as a ring) has even length, the ant started on an empty grid keeps coming back to its start, so it never builds a highway. It also discusses the classic highway.
5. A. Gajardo, A. Moreira, E. Goles, "Complexity of Langton's ant", *Discrete Applied Mathematics* 117(1–3):41–50, 2002. doi:10.1016/S0166-218X(00)00334-6. arXiv:nlin/0306022. The path of one ant can compute any boolean circuit.
6. A. Gajardo, V. Lutfalla, M. Rao, "Ants on the highway", *Natural Computing* 24(3):497–509, 2025. doi:10.1007/s11047-025-10018-9. arXiv:2409.10124. As listed in imfinn's literature report: rules with more letters that have arbitrarily many, or infinitely many, highways.

The checker:

- Y. K. Tan, M. J. H. Heule, M. O. Myreen, "cake_lpr: Verified Propagation Redundancy Checking in CakeML", TACAS 2021, LNCS, pp. 223–241. doi:10.1007/978-3-030-72013-1_12.
- Y. K. Tan, M. J. H. Heule, M. O. Myreen, "Verified Propagation Redundancy and Compositional UNSAT Checking in CakeML", *International Journal on Software Tools for Technology Transfer*, 2023, pp. 167–184. doi:10.1007/s10009-022-00690-y.

### What is ours

- A second, independent proof of the theorem, by another road: Lean proves the reduction to SAT, and cake_lpr checks LRAT proofs of the 12,753 SAT problems. We did not find this road for this question in the sources we searched. That does not prove that no one took it.
- The SAT problems are printed by the same Lean code that the theorem names. No second encoder, written by hand, sits between the proof and the checked files. The one unchecked step is the Lean compiler, which ran `emit`.
- A Lean proof of the empty-grid link (`rl_blank_classic`), with a bit-packed simulator that the kernel runs (`decide +kernel`, no `native_decide`). This is not the first Lean proof of that link either: Aether-254 proved it earlier (`BlankHighway.lean`, in its snapshot of 23 November 2026, as listed in imfinn's literature report).
- Not ours: the statement (imfinn, 29 November 2026); the bound up to period 48 (Jillhewar); the exclusion of shifts of one cell in each coordinate (Ke; in Lean by Aether-254); the first Lean proofs of the empty-grid link and of a finite picture that starts the classic highway (Aether-254); the ant (Langton, 1986); and its 104-step highway (Gale, 1993, crediting Propp; discussed again in reference 4).

Sources we could not read: the ConwayLife forum and LifeWiki (access was blocked).
We found no Coq, Isabelle or HOL work on this question.

## Limits

- **Rule RL only.** Rule LR is its mirror image: mirroring the plane swaps R and L. So the same results hold for LR, but LR is not formalised separately.
- **Blank background.** Outside a finite picture, every cell is white. Other backgrounds are not covered.
- **Periods above 104 are not covered by the theorem.** Solver-only results for periods 106 to 142 (no highway; a sample of the answers is proof-checked) are in [history/README.md](history/README.md), section 7.
- **Whether every finite picture leads to a highway at all is open.** The theorem says nothing about an ant that never settles.
- **Turns, not pictures.** Item 2 is about the ant's turns from some step on. It does not say which pictures lead to the classic highway, or how soon.
- **One outside checker.** Items 1 and 2 rest on CertFacts, which cake_lpr checked outside Lean.

## How it was made

This work was done with Claude, an AI assistant made by Anthropic.
Claude wrote the argument (PROOF.md), the Lean proof and the programs.

No human mathematician has refereed it.

Lean checks the proof. So a reader needs to check only the statement:
`Defs.lean`, `Statements.lean` and `Cert.lean`, with the short `Known.lean` and `Cnf.lean` they use,
and `Emit.lean`, which printed the files that cake_lpr checked.
`Statements.lean` also states the empty-grid theorem.
The reader must also trust the tools listed in [What you have to trust](#what-you-have-to-trust-and-what-you-do-not).

The work came in two rounds:

| Round | What | Where |
|---|---|---|
| First | Two independent Python encoders, Kissat, drat-trim proof checks, and a plain search up to period 50 | [history/README.md](history/README.md), [programs/README.md](programs/README.md) |
| Second | The Lean proof, the Lean encoder, the cake_lpr run on all 12,753 problems, and the empty-grid theorem | `lean/`, `sat/` |

## Folder layout

Paths are relative to this folder, `highway-104/`.

| Path | Contents |
|---|---|
| [`README.md`](README.md) | This page. |
| [`PROOF.md`](PROOF.md) | The argument on paper, with a table of where each part is formalised. |
| `lean/AntHighway/` | Definitions, statements and proofs (Lean 4 and Mathlib). |
| `lean/AntHighway/Blank.lean`, `lean/AntHighway/Blank/` | The proof of the empty-grid theorem, and its simulator. |
| [`lean/Emit.lean`](lean/Emit.lean) | The program `emit`, which prints the 12,753 SAT problems. |
| [`lean/Check.lean`](lean/Check.lean) | Prints both theorems and their axioms. |
| `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json` | The Lean project and its pinned versions. |
| [`sat/cert_driver.py`](sat/cert_driver.py) | The run: emit, CaDiCaL with LRAT, cake_lpr, one line per case. |
| `sat/results/` | `cert.tsv` (one line per case), `proof_sizes.tsv`, `SUMMARY.md`. |
| `sat/tests/` | Tests of the Lean encoder against `programs/core.py`. |
| [`sat/README.md`](sat/README.md) | The pipeline, the files, the columns of `cert.tsv`, the negative controls. |
| [`programs/README.md`](programs/README.md) | The two earlier Python encoders and a plain search in C. |
| [`history/README.md`](history/README.md) | What the earlier solver runs found. |
| [`ADR.md`](ADR.md) | Design decisions. |
| [`CLAUDE.md`](CLAUDE.md) | Notes for AI assistants that work on this folder. |
| `evidence/` (not in git) | The 12,753 compressed proofs and the raw files of the earlier runs. Not published yet. |

## License

MIT, like the rest of this repository: see [LICENSE](../LICENSE).
