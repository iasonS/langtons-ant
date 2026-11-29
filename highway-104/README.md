# No highway shorter than 104

**Langton's ant never settles into a highway shorter than 104 steps.
At 104 steps there is only one: the classic highway.**

This folder holds a proof. Lean 4 checks the argument.
A verified checker, cake_lpr, checks the 12,753 SAT problems the argument leaves.

> [!IMPORTANT]
> **Not the first proof.** imfinn published a Lean proof of the same theorem on 29 November 2026:
> [langton-two-black, release shortest-highway-v0.1.0](https://github.com/imfinn/langton-two-black/releases/tag/shortest-highway-v0.1.0).
> This folder is a second, independent proof by a different road:
> Lean proves the reduction, and a verified SAT-proof checker settles the cases.
> imfinn's [literature report](https://github.com/imfinn/langton-two-black/blob/4caa3b50cad72aeca8d39ed7b7b0dfca1650a6d0/shortest_highway/LITERATURE.md)
> lists the earlier partial results.

## Contents

- [The result](#the-result)
- [Status](#status)
- [The statement in Lean](#the-statement-in-lean)
- [How the proof works](#how-the-proof-works)
- [What you have to trust](#what-you-have-to-trust)
- [Check it yourself](#check-it-yourself)
- [What was known before](#what-was-known-before)
- [Limits](#limits)
- [How it was made](#how-it-was-made)
- [Layout](#layout)

## The result

Take Langton's ant with the classic rule.
On a white cell it turns right, on a black cell it turns left.
Then it flips the cell and steps forward.
Start it on any finite picture of black cells, on any cell, facing any way.

1. It never settles into a highway whose period is shorter than 104 steps.
2. If it settles into a highway of period 104, that highway is the classic one.
   From some step on, it makes the same 104 turns, over and over,
   as the ant on an empty grid does from step 9,977 on.
3. The classic highway exists: some finite picture starts it.

A highway of period P: from some step on, the ant repeats its motion every P steps,
moved each time by the same non-zero offset.

## Status

| Part | Checked by | Result |
|---|---|---|
| The whole argument | Lean 4 with Mathlib | `main_theorem` is proved. No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound` only. |
| 12,753 SAT problems have no solution | CaDiCaL 3.1.0 writes a proof of each (LRAT); cake_lpr checks it | 12,753 of 12,753 `s VERIFIED UNSAT` |

cake_lpr is a proof checker that is itself proved correct (it is built with CakeML).
The SAT problems are printed by the same Lean code the proof is about.

One fact comes from simulation, not from Lean:
the classic word is what the ant on an empty grid reads from step 9,977 on.

## The statement in Lean

From [`lean/AntHighway/Statements.lean`](lean/AntHighway/Statements.lean) and
[`lean/AntHighway/Main.lean`](lean/AntHighway/Main.lean):

```lean
def NoHighwayBelow104 : Prop :=
  ∀ σ : State, FinitePicture σ → ∀ (P : ℕ) (s : Cell), EventuallyHighway RL σ P s → 104 ≤ P

def Highway104IsClassic : Prop :=
  ∀ σ : State, FinitePicture σ → ∀ s : Cell, EventuallyHighway RL σ 104 s →
    ∃ t₁ j : ℕ, ∀ t : ℕ, t₁ ≤ t → turnAt RL σ t = classicWord.getD ((t + j) % 104) false

def ClassicExists : Prop :=
  ∃ σ : State, FinitePicture σ ∧ EventuallyHighway RL σ 104 (2, -2) ∧
    ∃ j : ℕ, ∀ t : ℕ, turnAt RL σ t = classicWord.getD ((t + j) % 104) false

theorem main_theorem :
    (CertFacts → NoHighwayBelow104 ∧ Highway104IsClassic) ∧ ClassicExists
```

The words come from [`Defs.lean`](lean/AntHighway/Defs.lean), about 100 lines.

| Name | Means |
|---|---|
| `State` | The colour of every cell, where the ant stands, and which way it faces. |
| `step` | Read the colour under the ant, turn, add one to the colour, move one cell forward. |
| `run ρ σ t` | The state after `t` steps. Step 0 is the first step. |
| `turnAt ρ σ t` | The letter read at step `t`. `true` is R. |
| `RL` | Colour 0 turns R, colour 1 turns L. Colours are read modulo 2. |
| `FinitePicture σ` | Only finitely many cells have a colour other than 0. |
| `EventuallyHighway ρ σ P s` | `P > 0` and `s ≠ 0`. From some step on, the position after `t + P` steps is the position after `t` steps plus `s`, with the same heading. |
| `classicWord` | The 104 letters of the classic highway, written out in [`Known.lean`](lean/AntHighway/Known.lean). |
| `CertFacts` | The 12,753 SAT problems `certCNF P s` have no solution ([`Cert.lean`](lean/AntHighway/Cert.lean)). |

Conventions: x grows to the right and y grows down. Heading 0 is up. R turns clockwise on screen.

## How the proof works

The written argument is [`PROOF.md`](PROOF.md). In short:

- A period is even, and the shift is at most half the period in each direction
  (PROOF.md section 1, `Basic.lean`).
- Turn the plane so that the ant climbs, and start the period when the ant is higher
  than ever before (sections 2 to 4, `Rotate.lean`, `Record.lean`).
- Then one period is just two strings of bits: which way each horizontal and each vertical move goes.
  The colours the ant meets follow from the earlier periods (sections 5 and 6, `NormalForm.lean`, `Converse.lean`).
- Those bit strings are the solutions of one SAT problem per period and shift
  (section 7, `Encode.lean`). Lean proves that every highway gives a solution (`EncodeSound.lean`).
- A real ant on a finite picture that settles into a highway follows such a two-sided highway
  from some step on (section 9, `RealAnt.lean`).
- So no solution for any period below 104 means no highway below 104.
  At 104, the problem with the two known solutions blocked has no solution either (`Main.lean`).

## What you have to trust

Trusted:

- Lean's kernel. It checks every proof.
- The Lean compiler and runtime. They printed the 12,753 problem files.
- cake_lpr and its small C wrapper.
- The bookkeeping: [`sat/results/cert.tsv`](sat/results/cert.tsv) gives the sha256 of every checked file.
  Printing them again from this code gives the same 12,753 files, byte for byte.

Not trusted:

- The SAT solver. Its proofs are checked.
- The Python programs and the written argument. Lean checks the argument.
- The AI that wrote all of this.

## Check it yourself

Lean (about 5 GB for Mathlib, then about a minute):

```sh
cd lean
lake exe cache get
lake build
lake env lean Check.lean     # prints the theorem and its axioms
```

One SAT problem, the hardest one (CaDiCaL and cake_lpr on your PATH):

```sh
lake build emit
.lake/build/bin/emit one 104 2 -2 c.cnf
cadical -q --lrat c.cnf c.lrat       # s UNSATISFIABLE, about a minute
cake_lpr c.cnf c.lrat                # s VERIFIED UNSAT
```

cake_lpr exits with 0 even when it rejects a proof. Only the line `s VERIFIED UNSAT` counts.

All 12,753 problems:

```sh
python3 -I ../sat/cert_driver.py -j 14
```

| Measured here | |
|---|---|
| Wall time, 14 workers | about 15 minutes |
| Solver time, all problems | 4,130 s (longest 81 s) |
| cake_lpr time, all problems | 1,426 s (longest 20 s) |
| Proofs | 12.2 GB uncompressed, 5.5 GB with zstd |

The driver keeps every proof, compressed, in `evidence/proofs/`.
Details: [`sat/results/SUMMARY.md`](sat/results/SUMMARY.md).

## What was known before

| Work | What it shows |
|---|---|
| imfinn, *Kernel-checked shortest highway v0.1.0*, [langton-two-black](https://github.com/imfinn/langton-two-black/releases/tag/shortest-highway-v0.1.0), 29 November 2026 | The same theorem, proved in Lean: no period below 104, and only the classic highway at 104. Lean's kernel checks a census of 1,986,469 boundary states (4 h 24 min). Published first. |
| Aether-254, [langtonsant](https://github.com/Aether-254/langtonsant) (Lean), November 2026 | Lean proofs that the empty-grid ant enters the classic highway, that no highway moves one cell in each direction per period (after Hao Ke), and that no highway has a period up to 13. |
| Hao Ke, [langtons-ant-core](https://github.com/kehao95/langtons-ant-core), October 2026 | Theorem D.1: for every finite picture and every period, no highway moves one cell in each direction. |
| Atharva Jillhewar, *Finite-Support Periodic Highways of Langton's Ant: Necessary Conditions, Transverse Exclusions, and Exact Search*, Zenodo v1.3, 31 July 2026, [doi:10.5281/zenodo.21716510](https://doi.org/10.5281/zenodo.21716510) | No highway of period 48 or less, by exact search. It says periods 50 to 102 are not addressed, and lists "is the classic highway the only one at 104" as open. Its finite test for "is this word a highway" is the same idea as our reduction. |
| CrazyDubya, pull request 17 of [CrazyDubya/projects](https://github.com/CrazyDubya/projects/pull/17), merged 20 September 2026 | A SAT catalogue of highways up to period 104 that fit in a 9×9 box: exactly one. |
| L. A. Bunimovich and S. E. Troubetzkoy, 1992 | The ant's path is never bounded. |
| D. Gale, J. Propp, S. Sutherland and S. Troubetzkoy, "Further travels with my ant", 1995 | Rules whose runs of letters all have even length never build a highway. |

The theorem itself is not new: imfinn published it first.
What this folder adds is a second proof by another road: Lean for the reduction to SAT problems,
and the verified checker cake_lpr for the problems.
We did not find that road for this question in the sources we searched.

## Limits

- Rule RL only. Its mirror image LR behaves the same way, mirrored, but it is not formalised here.
- The picture is blank outside a finite region.
- Periods above 104 are not covered. Solver runs found no highway from 106 to 142, but those runs are not checked.
- Whether every finite picture leads to a highway at all is a famous open problem. This says nothing about it.
- The link to step 9,977 of the empty-grid ant is by simulation.

## How it was made

With Claude, an AI assistant made by Anthropic.
Claude wrote the argument, the Lean proof and the programs.
No human mathematician has refereed it.
Lean checks the proof, so a reader only has to check the statement
(`Defs.lean`, `Known.lean`, `Statements.lean`, `Cert.lean`) and trust the tools above.

## Layout

| Path | What |
|---|---|
| `lean/AntHighway/Defs.lean` | The ant, the highway, the conventions. |
| `lean/AntHighway/Statements.lean` | The three results, stated. |
| `lean/AntHighway/Main.lean` | `main_theorem`. |
| `lean/AntHighway/*.lean` | The proof, one file per part of PROOF.md. |
| `lean/Emit.lean` | Prints the 12,753 SAT problems. |
| `sat/cert_driver.py` | Solves and checks every problem. |
| `sat/results/cert.tsv` | One line per problem: sha256 of the file and of the proof, times, verdicts. |
| `sat/tests/` | The Lean encoder against `programs/core.py`: the same problems up to renaming, 12,753 of 12,753. |
| `programs/` | The two earlier SAT programs, from 22 November 2026. |
| `PROOF.md` | The written argument. |
