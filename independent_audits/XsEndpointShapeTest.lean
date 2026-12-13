import Mathlib

namespace XsEndpointShapeTest

def H1 : Prop :=
let key := (fun F => let I := fun v => F.filter fun a => v ∈ a
let cI := fun v n => ((I v).filter fun a => a.card = n).card
let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
let e0 := fun a => a.card
let mx := fun x c => let y := (x + c) % (2 ^ 16)
let z := y ^^^ (y >>> 7)
let w := (z + (z <<< 3) + 31159) % (2 ^ 16)
w ^^^ (w >>> 5)
let vs := fun vc ec v => (vc v + (I v).sum fun a => mx (ec a) 54929) % (2 ^ 16)
let es := fun vc ec a => (ec a + a.sum fun v => mx (vc v) 52015) % (2 ^ 16)
let v1 := fun v => vs v0 e0 v
let e1 := fun a => es v0 e0 a
let v2 := fun v => vs v1 e1 v
let e2 := fun a => es v1 e1 a
let v3 := fun v => vs v2 e2 v
let e3 := fun a => es v2 e2 a
let v4 := fun v => vs v3 e3 v
let e4 := fun a => es v3 e3 a
let fv := fun x => mx x 30731
let fe := fun x => mx x 39043 + 3 * x
let s := (F.biUnion id).card
(s * 16 + F.card) * (2 ^ 16) +
(F.card + 13 * s + (Finset.univ.sum fun v => fv (v4 v)) +
F.sum fun a => fe (e4 a)) % (2 ^ 16))
let q := fun H z => (H.filter fun m => m ≠ z ∧ (m ∩ z).Nonempty).card
let M := fun H x => x ∈ H ∧ (∀ m ∈ H, m.card ≤ x.card) ∧
∀ m ∈ H, m.card = x.card → q H m ≤ q H x
let V : Finset (Finset (Fin 13)) → Prop := fun F =>
(∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
(∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
(∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23
let D : Finset (Finset (Fin 13)) → Prop := fun F =>
6 ≤ F.card ∧ F.card ≤ 11 ∧ (F.biUnion id).card = 12
∃ T : Finset (Finset (Finset (Fin 13))),
(∀ F ∈ T, V F ∧ D F) ∧
(∀ F ∈ T, ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
(∀ G : Finset (Finset (Fin 13)), V G → D G →
(∃ x, M G x ∧ (∀ y, M G y → key (G.erase x) ≤ key (G.erase y)) ∧
0 ≤ key (G.erase x) ∧ key (G.erase x) < 12345678) →
∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))

#check H1

end XsEndpointShapeTest
