import AntHighway.Cert

/-!
# `emit`: write the SAT problems of `certCases` as DIMACS files

Each file is exactly the text `toDimacs (certCNF P s)` (`Cnf.lean`, `Cert.lean`): the emitter
computes that `String` with the same functions and writes it, nothing streamed or re-printed.
Before writing a file it checks that no clause has the literal `0` and that every literal is at
most the header variable count (`maxVar`) in size; otherwise it prints an error and exits with
code 1, leaving that file unwritten.

Commands (binary `.lake/build/bin/emit`):

* `emit all OUTDIR [FROM TO] [-j N]` — the cases `certCases[i]` for `FROM ≤ i < TO` (default:
  all 12,753), file `OUTDIR/<P>_<sx>_<sy>.cnf`, with `N` worker threads (default 1).
* `emit one P SX SY OUTFILE [--noblock]` — one case; `--noblock` writes `encode RL P s` without
  the blocking clauses of `certCNF`.
* `emit list` — print `i P sx sy` for every case of `certCases`.
* `emit rule RULE P SX SY OUTFILE` — `encode ρ P s` for another rule (letters `L`/`R`), for tests.

For every file written it prints one TSV line `P sx sy nvars nclauses` (with `-j N > 1` the
lines come in the order the files are finished).
-/

open AntHighway

namespace Emit

/-- No clause has the literal `0`, and every literal is at most `V` in size. -/
def litsOk (F : CNF) (V : ℕ) : Bool :=
  F.all (fun C => C.all (fun l => l != 0 && l.natAbs ≤ V))

/-- The problem of one case: `certCNF P s`, or only `encode RL P s` with `noblock`. -/
def caseCNF (P : ℕ) (s : Cell) (noblock : Bool) : CNF :=
  if noblock then encode RL P s else certCNF P s

/-- The file name of a case. -/
def fileName (P : ℕ) (s : Cell) : String := s!"{P}_{s.1}_{s.2}.cnf"

/-- Check and write one case; print its TSV line. -/
def emitCase (P : ℕ) (s : Cell) (noblock : Bool) (path : System.FilePath) : IO Unit := do
  let F := caseCNF P s noblock
  let V := maxVar F
  unless litsOk F V do
    IO.eprintln s!"emit: case {P} {s.1} {s.2}: a clause has the literal 0 or a literal \
      larger than {V}; aborting"
    IO.Process.exit 1
  IO.FS.writeFile path (toDimacs F)
  IO.println s!"{P}\t{s.1}\t{s.2}\t{V}\t{F.length}"

/-- `emit all`: cases `FROM ≤ i < TO` of `certCases`, worker `w` takes `i ≡ FROM + w (mod N)`. -/
def runAll (out : System.FilePath) (lo hi jobs : ℕ) : IO Unit := do
  IO.FS.createDirAll out
  let cases := certCases.toArray
  let hi := min hi cases.size
  let jobs := max jobs 1
  let worker (w : ℕ) : IO Unit := do
    let mut i := lo + w
    while i < hi do
      let (P, s) := cases[i]!
      emitCase P s false (out / fileName P s)
      i := i + jobs
  if jobs = 1 then
    worker 0
  else
    let tasks ← (List.range jobs).mapM (fun w => IO.asTask (worker w) Task.Priority.dedicated)
    for t in tasks do
      match ← IO.wait t with
      | .ok _ => pure ()
      | .error err => throw err

def usage : String :=
  "usage: emit all OUTDIR [FROM TO] [-j N] | emit one P SX SY OUTFILE [--noblock] | \
    emit list | emit rule RULE P SX SY OUTFILE"

def fail (msg : String) : IO UInt32 := do
  IO.eprintln msg
  IO.eprintln usage
  return 2

/-- Split off a trailing `-j N`. -/
def jobsArg : List String → Option (List String × ℕ)
  | [] => some ([], 1)
  | ["-j", n] => n.toNat?.map (fun k => ([], k))
  | a :: rest => (jobsArg rest).map (fun p => (a :: p.1, p.2))

/-- A rule from its letters (`R` = true); `none` for an empty or bad word. -/
def parseRule (w : String) : Option Rule :=
  match w.toList.mapM (fun c =>
      if c = 'R' then some true else if c = 'L' then some false else none) with
  | some (b :: bs) => some ⟨b :: bs, by simp⟩
  | _ => none

/-- `emit rule`: write `encode ρ P s` for any rule (tests only). -/
def runRule (w p sx sy out : String) : IO UInt32 := do
  match parseRule w, p.toNat?, sx.toInt?, sy.toInt? with
  | some ρ, some P, some x, some y =>
    let F := encode ρ P (x, y)
    let V := maxVar F
    unless litsOk F V do
      IO.eprintln s!"emit: rule {w} case {P} {x} {y}: a clause has the literal 0 or a literal \
        larger than {V}; aborting"
      IO.Process.exit 1
    IO.FS.writeFile out (toDimacs F)
    IO.println s!"{P}\t{x}\t{y}\t{V}\t{F.length}"
    return 0
  | _, _, _, _ => fail s!"emit rule: cannot read RULE P SX SY from {w} {p} {sx} {sy}"

def runOne (p sx sy out : String) (noblock : Bool) : IO UInt32 := do
  match p.toNat?, sx.toInt?, sy.toInt? with
  | some P, some x, some y =>
    emitCase P (x, y) noblock out
    return 0
  | _, _, _ => fail s!"emit one: cannot read P SX SY from {p} {sx} {sy}"

end Emit

open Emit in
def main (args : List String) : IO UInt32 := do
  match args with
  | "all" :: out :: rest =>
    match jobsArg rest with
    | some ([], j) => runAll out 0 certCases.length j; return 0
    | some ([a, b], j) =>
      match a.toNat?, b.toNat? with
      | some lo, some hi => runAll out lo hi j; return 0
      | _, _ => fail s!"emit all: cannot read FROM TO from {a} {b}"
    | _ => fail "emit all: bad arguments"
  | ["one", p, sx, sy, out] => runOne p sx sy out false
  | ["one", p, sx, sy, out, "--noblock"] => runOne p sx sy out true
  | ["list"] =>
    let mut i := 0
    for c in certCases do
      IO.println s!"{i}\t{c.1}\t{c.2.1}\t{c.2.2}"
      i := i + 1
    return 0
  | ["rule", w, p, sx, sy, out] => runRule w p sx sy out
  | _ => fail "emit: unknown command"
