import AntHighway.Cert

/-!
# Sanity checks of the case list

Two counts that a reader can compare with PROOF.md section 3 and with the 12,753 problems
of `certCases` (`Cert.lean`), and `certFacts_iff`: `CertFacts` speaks of exactly the problems
of `certCases`, the list that `emit` prints. Nothing else uses them.
-/

namespace AntHighway

/-- Sanity check of the case list: 12,051 cases below 104 (PROOF.md section 3). -/
theorem casesBelow104_length : casesBelow104.length = 12051 := by
  decide +kernel

/-- Sanity check of the case list: 702 cases at 104 (PROOF.md section 3). -/
theorem shifts_104_length : (shifts 104).length = 702 := by
  decide +kernel

/-- `CertFacts` says that no problem of `certCases`, the list that `emit` prints, has a
solution. -/
theorem certFacts_iff : CertFacts ↔ ∀ c ∈ certCases, ¬ Satisfiable (certCNF c.1 c.2) := by
  simp only [CertFacts, certCases, List.forall_mem_append, List.forall_mem_map]

end AntHighway
