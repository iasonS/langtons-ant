import AntHighway.Encode
import AntHighway.Known

/-!
# The SAT problems the verified checker settles

`certCNF P s` is the problem printed by `lake exe emit` for one case. `CertFacts` says that
none of them has a solution; cake_lpr checks that, file by file. Lean proves everything else.

THIS FILE IS FROZEN.
-/

namespace AntHighway

/-- The printed SAT problem of one case. At `(104, (2,-2))` the two known words are blocked. -/
def certCNF (P : ℕ) (s : Cell) : CNF :=
  encode RL P s ++
    (if P = 104 ∧ s = (2, -2) then knownWords.map (fun k => blockClause P k.1 k.2) else [])

/-- Every case: the 12,051 below period 104, then the 702 at period 104. -/
def certCases : List (ℕ × Cell) := casesBelow104 ++ (shifts 104).map (fun s => (104, s))

/-- What the verified checker establishes, case by case (12,051 + 702 problems). -/
def CertFacts : Prop :=
  (∀ c ∈ casesBelow104, ¬ Satisfiable (certCNF c.1 c.2)) ∧
    (∀ s ∈ shifts 104, ¬ Satisfiable (certCNF 104 s))

end AntHighway
