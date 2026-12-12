import OMAStatements.S_toy_scan_bucket31
import Mathlib

namespace OMA.R_toy_scan_bucket31_R1

def H1 : Prop :=
  ∃ C : Finset (Finset (Finset (Fin 13))),
    (∅ : Finset (Finset (Fin 13))) ∈ C ∧
    (∀ F ∈ C, (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
      (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23) ∧
    (∀ F ∈ C, ∀ x : Finset (Fin 13), x ∉ F →
      (∀ a ∈ insert x F, 3 ≤ a.card ∧ a.card ≤ 5) →
      (∀ a ∈ insert x F, ∀ b ∈ insert x F, a ≠ b → (a ∩ b).card ≤ 1) →
      (∑ a ∈ insert x F, (a.card.choose 2 - 1)) ≤ 23 →
      (∀ m ∈ insert x F, m.card ≤ x.card) →
      (∀ m ∈ insert x F, m.card = x.card →
        ((insert x F).filter fun b => (b ∩ m).Nonempty).card ≤
        ((insert x F).filter fun b => (b ∩ x).Nonempty).card) →
      31 ≤ ∑ a ∈ F, ∑ v ∈ a, 2 ^ v.val ∧ ∑ a ∈ F, ∑ v ∈ a, 2 ^ v.val < 32 →
      ∃ F' ∈ C, ∃ e : Fin 13 ≃ Fin 13, insert x F = F'.image (Finset.map e.toEmbedding)) ∧
    (∀ F ∈ C,
      (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) →
      (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23 →
      6 ≤ F.card → F.card ≤ 11 → (F.biUnion id).card = 12 →
      ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
        A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
        B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
        A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
    (∀ F : Finset (Finset (Fin 13)),
      (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) →
      (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23 →
      31 ≤ ∑ a ∈ F, ∑ v ∈ a, 2 ^ v.val ∧ ∑ a ∈ F, ∑ v ∈ a, 2 ^ v.val < 32 →
      F ∈ C)

def H2 : Prop :=
  ∀ F : Finset (Finset (Fin 13)),
    (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) →
    (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) →
    (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23 →
    (∑ a ∈ F, ∑ v ∈ a, 2 ^ v.val) = 31 →
    F = {Finset.univ.filter fun v : Fin 13 => v.val < 5}

theorem main : H1 → H2 → type_of% @OMA.S_toy_scan_bucket31.main := by
  intro h1 _h2
  exact h1

end OMA.R_toy_scan_bucket31_R1
