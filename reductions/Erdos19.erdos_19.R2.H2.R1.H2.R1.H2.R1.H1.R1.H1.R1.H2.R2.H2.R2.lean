import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2
import Mathlib

/-!
# Reduction `R2` of the Brooks high-degree residual
`Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.H2`

Direct disjoint-pair compression split.  If enough disjoint pairs are available,
they can share colors and the hypergraph is `n`-edge-colorable.  The residual is
the compression-deficient near-projective/matching-defect branch.
-/

section

open Finset

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R2

/-- Compression by disjoint pairs. -/
def H1 : Prop := ∀ (n : ℕ) (K : Finset (Finset (Fin n))),
  2 ≤ n → (∃ t : ℕ, ∃ left right : Fin t → K,
  Function.Injective (Sum.elim left right) ∧
  (∀ i, Disjoint (left i).val (right i).val) ∧ K.card ≤ n + t) →
  ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- High-degree critical residual with insufficient disjoint-pair compression. -/
def H2 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))),
  (∃ T ∈ K, n < ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  ¬ (∃ t : ℕ, ∃ left right : Fin t → K,
  Function.Injective (Sum.elim left right) ∧
  (∀ i, Disjoint (left i).val (right i).val) ∧ K.card ≤ n + t) →
  3 ≤ r → 2*r*r-r ≤ n → (∃ T ∈ K, T.card = r) →
  (∀ A ∈ K, r ≤ A.card) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
  (∃ A ∈ K, r < A.card) → 2*n + 1 ≤ K.card → (∀ A ∈ K, A.card < 2*r) →
  ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro hcomp hresidual n r K hhigh hB hS hr
  classical
  intro hn_ge hpack witness hsize hlin hcrit hthree hnonunif hKbig hmaxrank
    hsmalldeg hspectralT hgating hbounded hspectralS hbiginc hr4n28 hsmallfinite
  obtain ⟨T, hT, hTc⟩ := witness
  have hn2 : 2 ≤ n := by
    have hle := Finset.card_le_card (Finset.subset_univ T)
    rw [Finset.card_univ, Fintype.card_fin, hTc] at hle
    omega
  by_cases hexists : (∃ t : ℕ, ∃ left right : Fin t → K,
  Function.Injective (Sum.elim left right) ∧
  (∀ i, Disjoint (left i).val (right i).val) ∧ K.card ≤ n + t)
  · exact hcomp n K hn2 hexists
  · exact hresidual n r K hhigh hexists hr hn_ge ⟨T, hT, hTc⟩ hsize hlin hcrit
      hthree hnonunif hKbig hmaxrank

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R2

end
