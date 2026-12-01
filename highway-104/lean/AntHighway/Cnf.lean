import AntHighway.Normal

/-!
# CNF formulas, their meaning, and how they are printed

A literal is a non-zero integer (DIMACS): `v` is "variable `v` is true", `-v` is "it is false".
`Satisfiable F` is the usual meaning; a verified checker (cake_lpr) establishes the opposite
for the printed files, case by case.

The numbering of the bit variables is fixed here (it is the numbering of `PROOF.md` and of the
two Python programs): `e m` is `m + 1`, `u m` is `M + m + 1`, `T r` is `P + r + 1` (`M = P / 2`).
The blocking clause below relies on it, and `encode` (in `Encode.lean`) must use it.

THIS FILE IS FROZEN.
-/

namespace AntHighway

/-- A clause: a list of literals, true when one of them is true. -/
abbrev Clause := List ℤ
/-- A CNF formula: a list of clauses, true when every one of them is true. -/
abbrev CNF := List Clause

/-- The value of a literal under an assignment of the variables. -/
def litTrue (a : ℕ → Bool) (l : ℤ) : Bool := if 0 < l then a l.natAbs else !(a l.natAbs)

/-- Some assignment makes every clause true. -/
def Satisfiable (F : CNF) : Prop := ∃ a : ℕ → Bool, ∀ C ∈ F, ∃ l ∈ C, litTrue a l = true

/-- Variable of the bit `e m`. -/
def varE (_P m : ℕ) : ℕ := m + 1
/-- Variable of the bit `u m`. -/
def varU (P m : ℕ) : ℕ := P / 2 + m + 1
/-- Variable of the turn `T r` (true = R). -/
def varT (P r : ℕ) : ℕ := P + r + 1

/-- The clause that forbids one choice of the bits: true iff some `e m` or `u m` (`m < M`)
differs from the given lists. Same literals, same order as `block()` in the Python programs. -/
def blockClause (P : ℕ) (eb ub : List Bool) : Clause :=
  (List.range (P / 2)).map (fun m =>
      if eb.getD m false then -((varE P m : ℕ) : ℤ) else ((varE P m : ℕ) : ℤ)) ++
  (List.range (P / 2)).map (fun m =>
      if ub.getD m false then -((varU P m : ℕ) : ℤ) else ((varU P m : ℕ) : ℤ))

/-- The largest variable that occurs. -/
def maxVar (F : CNF) : ℕ := F.foldl (fun acc C => C.foldl (fun a l => max a l.natAbs) acc) 0

/-- DIMACS text: header `p cnf V C`, then one clause per line ended by `0`.
The printer must only be used on formulas without the literal `0` (the emitter checks this). -/
def toDimacs (F : CNF) : String :=
  F.foldl (fun acc C => acc ++ " ".intercalate (C.map toString) ++ " 0\n")
    s!"p cnf {maxVar F} {F.length}\n"

end AntHighway
