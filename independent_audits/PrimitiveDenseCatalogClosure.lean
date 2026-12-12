import E19m.SIFinalReductionScanInsertion

namespace PrimitiveDenseCatalogClosure

open Finset E19Atomic E19AtomicMask E19Sat

/-- Primitive dense catalog closure package, using only Finset/Nat/Mathlib vocabulary in
the proposition itself.  Artifact keys, cursors, and catalog hashes deliberately do not
appear here; they are only untrusted hints inside any proof of this proposition. -/
def H : Prop :=
  ∃ S : ℕ → Finset (Finset (Fin 13)), S 0 = ∅ ∧
    (∀ i B,
      3 ≤ B.card ∧ B.card ≤ 5 ∧
        (∀ U ∈ S i, (B ∩ U).card ≤ 1) ∧
        (∑ U ∈ S i, if U.card = 3 then 2 else if U.card = 4 then 5 else 9) +
          (if B.card = 3 then 2 else if B.card = 4 then 5 else 9) ≤ 23 ∧
        (∀ u ∈ insert B (S i),
          toLex (u.card,
            ∑ v ∈ insert B (S i), if v ≠ u ∧ (v ∩ u).Nonempty then 1 else 0) ≤
          toLex (B.card,
            ∑ v ∈ insert B (S i), if v ≠ B ∧ (v ∩ B).Nonempty then 1 else 0)) →
      (∃ C, insert B (S i) ⊆ C ∧
        (∀ b ∈ C, 3 ≤ b.card ∧ b.card ≤ 5) ∧
        (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1) ∧
        6 ≤ C.card ∧ C.card ≤ 11 ∧
        12 ≤ (C.biUnion id).card ∧
        (∑ b ∈ C, (b.card.choose 2 - 1)) ≤ 23) →
      ∃ j, ∃ e : Fin 13 ≃ Fin 13,
        S j = (insert B (S i)).image (Finset.map e.toEmbedding)) ∧
    (∀ i, 6 ≤ (S i).card ∧ (S i).card ≤ 11 ∧ 12 ≤ ((S i).biUnion id).card →
      ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
        (A ∈ S i ∨ A.card = 2 ∧ ∀ U ∈ S i, (A ∩ U).card ≤ 1) →
        (B ∈ S i ∨ B.card = 2 ∧ ∀ U ∈ S i, (B ∩ U).card ≤ 1) →
        A ≠ B → (A ∩ B).Nonempty → c A ≠ c B)

#print H

end PrimitiveDenseCatalogClosure
