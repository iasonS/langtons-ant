import AntHighway.Encode
import AntHighway.EncodeSound.Families

/-!
# Theorem B, the direction the proof needs (PROOF.md section 7)

A normal word, with every other variable set to its meaning, satisfies every clause of
`encode`, and every blocking clause of a word it differs from.

The assignment is `Enc.wordAssign ρ P s e u` (the header of `Encode.lean`). The work is in
`EncodeSound/`: `Word` (the range lemma and the start picture of PROOF.md section 6),
`Generic` (walk, row and exactly-one clauses), `Families` (one lemma per clause family).
-/

namespace AntHighway

theorem encode_satisfiable {ρ : Rule} {P : ℕ} {s : Cell} {e u : ℕ → Bool}
    (hP : 0 < P) (hPe : Even P) (hs : s ∈ shifts P) (hw : IsNormalWord ρ P s e u)
    (blocked : List (List Bool × List Bool))
    (hdiff : ∀ k ∈ blocked, ∃ m, m < P / 2 ∧ (e m ≠ k.1.getD m false ∨ u m ≠ k.2.getD m false)) :
    Satisfiable (encode ρ P s ++ blocked.map (fun k => blockClause P k.1 k.2)) := by
  have hP2 : P % 2 = 0 := Nat.even_iff.mp hPe
  refine ⟨Enc.wordAssign ρ P s e u, fun C hC => ?_⟩
  rcases List.mem_append.mp hC with hC | hC
  · exact EncSound.encode_clauses_sat hP hP2 hs hw C hC
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hC
    obtain ⟨m, hm, hd⟩ := hdiff k hk
    exact EncSound.blockClause_sat hm hd

end AntHighway
