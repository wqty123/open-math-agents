import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2
import Mathlib

/-!
# Reduction `R1` of the Brooks high-degree residual
`Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.H2`

Useful-pair compression split.  The first branch is the constant-free finite
content of the large-edge useful-pair argument of Kang--Kelly--Kühn--Methuku--
Osthus.  The second branch retains only the high-degree critical core together
with the negative information that no sufficiently large useful-pair
configuration exists.
-/

section

open Finset

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1

/-- Useful-pair compression closure.  If `K` has `n+t` edges and contains `2t`
distinct pairwise-intersecting edges arranged into `t` useful pairs, then it is
`n`-edge-colorable. -/
def H1 : Prop := ∀ (n t : ℕ) (K : Finset (Finset (Fin n))),
  2 ≤ n → K.card = n + t →
  (∃ left right : Fin t → K,
  Function.Injective (Sum.elim left right) ∧
  (∀ a b : Fin t ⊕ Fin t, a ≠ b →
    (((Sum.elim left right a).val ∩ (Sum.elim left right b).val).Nonempty)) ∧
  (∀ i, (((left i).val ∩ (right i).val).Nonempty) ∧
    (((Finset.univ : Finset K).filter fun g => g ≠ left i ∧ g ≠ right i ∧
      ((left i).val ∩ (g).val).Nonempty ∧ ((right i).val ∩ (g).val).Nonempty).card ≤ n - 2))) →
  ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- High-degree critical residual with no maximal useful-pair configuration. -/
def H2 : Prop := ∀ (n r : ℕ) (K : Finset (Finset (Fin n))),
  (∃ T ∈ K, n < ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  ¬ (∃ left right : Fin (K.card - n) → K,
  Function.Injective (Sum.elim left right) ∧
  (∀ a b : Fin (K.card - n) ⊕ Fin (K.card - n), a ≠ b →
    (((Sum.elim left right a).val ∩ (Sum.elim left right b).val).Nonempty)) ∧
  (∀ i, (((left i).val ∩ (right i).val).Nonempty) ∧
    (((Finset.univ : Finset K).filter fun g => g ≠ left i ∧ g ≠ right i ∧
      ((left i).val ∩ (g).val).Nonempty ∧ ((right i).val ∩ (g).val).Nonempty).card ≤ n - 2))) →
  3 ≤ r → 2*r*r-r ≤ n → (∃ T ∈ K, T.card = r) →
  (∀ A ∈ K, r ≤ A.card) →
  (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
  (∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card) →
  (∃ T ⊆ K, T.card = 3 ∧ ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) →
  (∃ A ∈ K, r < A.card) → 2*n + 1 ≤ K.card → (∀ A ∈ K, A.card < 2*r) →
  ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro huseful hresidual n r K hhigh hB hS hr
  classical
  intro hn_ge hpack witness hsize hlin hcrit hthree hnonunif hKbig hmaxrank
    hsmalldeg hspectralT hgating hbounded hspectralS hbiginc hr4n28 hsmallfinite
  obtain ⟨T, hT, hTc⟩ := witness
  have hn2 : 2 ≤ n := by
    have hle := Finset.card_le_card (Finset.subset_univ T)
    rw [Finset.card_univ, Fintype.card_fin, hTc] at hle
    omega
  by_cases hconfig : (∃ left right : Fin (K.card - n) → K,
  Function.Injective (Sum.elim left right) ∧
  (∀ a b : Fin (K.card - n) ⊕ Fin (K.card - n), a ≠ b →
    (((Sum.elim left right a).val ∩ (Sum.elim left right b).val).Nonempty)) ∧
  (∀ i, (((left i).val ∩ (right i).val).Nonempty) ∧
    (((Finset.univ : Finset K).filter fun g => g ≠ left i ∧ g ≠ right i ∧
      ((left i).val ∩ (g).val).Nonempty ∧ ((right i).val ∩ (g).val).Nonempty).card ≤ n - 2)))
  · have htcard : K.card = n + (K.card - n) := by omega
    exact huseful n (K.card - n) K hn2 htcard hconfig
  · exact hresidual n r K hhigh hconfig hr hn_ge ⟨T, hT, hTc⟩ hsize hlin hcrit
      hthree hnonunif hKbig hmaxrank

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1

end
