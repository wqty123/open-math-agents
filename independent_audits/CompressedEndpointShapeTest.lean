import Mathlib
open Finset

def CompressedEndpointShape : Prop :=
  let key := (fun F =>
  let I := fun v => F.filter fun a => v ∈ a
  let cI := fun v n => ((I v).filter fun a => a.card = n).card
  let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
  let e0 := fun a => a.card
  let vp := fun x => x * x + 1234577 * x + 891011
  let ep := fun x => x * x + 314159 * x + 271828
  let vs := fun vc ec v => (vc v + (I v).sum fun a => vp (ec a)) % (2 ^ 64)
  let es := fun vc ec a => (ec a + a.sum fun v => ep (vc v)) % (2 ^ 64)
  let v1 := fun v => vs v0 e0 v
  let e1 := fun a => es v0 e0 a
  let v2 := fun v => vs v1 e1 v
  let e2 := fun a => es v1 e1 a
  let fv := fun x => x * x + 161803 * x
  let fe := fun x => 3 * (x * x) + 891011 * x
  let s := (F.biUnion id).card
  (s * 16 + F.card) * (2 ^ 64) +
    (F.card + 13 * s + (Finset.univ.sum fun v => fv (v2 v)) +
      F.sum fun a => fe (e2 a)) % (2 ^ 64))
  let V : Finset (Finset (Fin 13)) → Prop := fun F =>
    (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
    (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
    (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23
  ∃ C : Finset (Finset (Finset (Fin 13))),
    ∅ ∈ C ∧
    (∀ F ∈ C, V F) ∧
    (∀ F ∈ C, ∀ x : Finset (Fin 13), x ∉ F → V (insert x F) →
      (∀ m ∈ insert x F, m.card ≤ x.card) →
      (∀ m ∈ insert x F, m.card = x.card →
        ((insert x F).filter fun b => (b ∩ m).Nonempty).card ≤
        ((insert x F).filter fun b => (b ∩ x).Nonempty).card) →
      0 ≤ key F ∧ key F < 1 →
      ∃ F' ∈ C, ∃ e : Fin 13 ≃ Fin 13, insert x F = F'.image (Finset.map e.toEmbedding)) ∧
    (∀ F ∈ C, V F → 6 ≤ F.card → F.card ≤ 11 → (F.biUnion id).card = 12 →
      ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
        A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
        B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
        A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
    (∀ F : Finset (Finset (Fin 13)), V F → 0 ≤ key F ∧ key F < 1 → F ∈ C)
