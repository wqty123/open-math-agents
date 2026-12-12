# Erdos19 round3 minimum-parent key specification

This file is the lossless transport copy requested by the mother session.

## Round3 key lambda

```lean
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
  let v3 := fun v => vs v2 e2 v
  let e3 := fun a => es v2 e2 a
  let fv := fun x => x * x + 161803 * x
  let fe := fun x => 3 * (x * x) + 891011 * x
  let s := (F.biUnion id).card
  (s * 16 + F.card) * (2 ^ 64) +
    (F.card + 13 * s + (Finset.univ.sum fun v => fv (v3 v)) +
      F.sum fun a => fe (e3 a)) % (2 ^ 64))
```

## Minimum-parent endpoint template / exact shape prototype

```lean
def LeafMinParentShape : Prop :=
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
  let v3 := fun v => vs v2 e2 v
  let e3 := fun a => es v2 e2 a
  let fv := fun x => x * x + 161803 * x
  let fe := fun x => 3 * (x * x) + 891011 * x
  let s := (F.biUnion id).card
  (s * 16 + F.card) * (2 ^ 64) +
    (F.card + 13 * s + (Finset.univ.sum fun v => fv (v3 v)) +
      F.sum fun a => fe (e3 a)) % (2 ^ 64))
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
        0 ≤ key (G.erase x) ∧ key (G.erase x) < 1) →
      ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))
```

## Minimum-parent witness definitions and signatures

```lean
def MinParentWitness (key : Fam → Nat) (G : Fam) (x : Finset (Fin 13)) : Prop :=
  MaximalSI G x ∧ ∀ y, MaximalSI G y → key (G.erase x) ≤ key (G.erase y)

theorem exists_minParentWitness (key0 : Fam → Nat) (G : Fam) (hne : G.Nonempty) :
    ∃ x, MinParentWitness key0 G x := by
  classical
  rcases exists_maximalSI G hne with ⟨x0,hx0⟩
  let S := G.filter fun x => MaximalSI G x
  have hS : S.Nonempty := by
    refine ⟨x0,?_⟩
    exact Finset.mem_filter.mpr ⟨hx0.1,hx0⟩
  rcases Finset.exists_min_image S (fun x => key0 (G.erase x)) hS with ⟨x,hxS,hminS⟩
  have hxmax : MaximalSI G x := (Finset.mem_filter.mp hxS).2
  refine ⟨x,hxmax,?_⟩
  intro y hymax
  have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hymax.1,hymax⟩
  exact hminS y hyS
```

## Root bound theorem

```lean
theorem key3_lt_rootBound_of_card_le (B : Finset (Finset (Fin 13))) (hcard : B.card ≤ 11) :
    key3 B < 220 * modulus
```

`modulus := 2^64`; numerically `220 * 2^64 = 4058283696216101355520`.
