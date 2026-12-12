import Mathlib
open Finset



def LeafMinParentShapeShard0 : Prop :=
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
        2168605787170545594234 ≤ key (G.erase x) ∧ key (G.erase x) < 3102823013038459562302) →
      ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))



def LeafMinParentShapeShard1 : Prop :=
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
        3102823013038459562302 ≤ key (G.erase x) ∧ key (G.erase x) < 3348709655926153401402) →
      ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))



def LeafMinParentShapeShard2 : Prop :=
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
        3348709655926153401402 ≤ key (G.erase x) ∧ key (G.erase x) < 3379284357044608683308) →
      ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))



def LeafMinParentShapeShard3 : Prop :=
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
        3379284357044608683308 ≤ key (G.erase x) ∧ key (G.erase x) < 3387728678629514925720) →
      ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))



def LeafMinParentShapeShard4 : Prop :=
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
        3387728678629514925720 ≤ key (G.erase x) ∧ key (G.erase x) < 3395710098058701355177) →
      ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))



def LeafMinParentShapeShard5 : Prop :=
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
        3395710098058701355177 ≤ key (G.erase x) ∧ key (G.erase x) < 3401227744458495137781) →
      ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))



def LeafMinParentShapeShard6 : Prop :=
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
        3401227744458495137781 ≤ key (G.erase x) ∧ key (G.erase x) < 3407068369733912813183) →
      ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))



def LeafMinParentShapeShard7 : Prop :=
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
        3407068369733912813183 ≤ key (G.erase x) ∧ key (G.erase x) < 3412646194143385024075) →
      ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))



def LeafMinParentShapeShard8 : Prop :=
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
        3412646194143385024075 ≤ key (G.erase x) ∧ key (G.erase x) < 3414786462957165550110) →
      ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))



def LeafMinParentShapeShard9 : Prop :=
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
        3414786462957165550110 ≤ key (G.erase x) ∧ key (G.erase x) < 3416903604434902793494) →
      ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = F.image (Finset.map e.toEmbedding))


