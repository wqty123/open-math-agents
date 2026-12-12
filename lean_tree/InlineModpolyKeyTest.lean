import ModPolyInvariantKeyClean

open Finset

def inlineModpolyKey (B : Finset (Finset (Fin 13))) : Nat :=
  (fun F =>
    let I : Fin 13 → Finset (Finset (Fin 13)) := fun v => F.filter fun a => v ∈ a
    let cI : Fin 13 → Nat → Nat := fun v n => ((I v).filter fun a => a.card = n).card
    let v0 : Fin 13 → Nat := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
    let e0 : Finset (Fin 13) → Nat := fun a => a.card
    let vp : Nat → Nat := fun x => x * x + 1234577 * x + 891011
    let ep : Nat → Nat := fun x => x * x + 314159 * x + 271828
    let vs : (Fin 13 → Nat) → (Finset (Fin 13) → Nat) → Fin 13 → Nat :=
      fun vc ec v => (vc v + (I v).sum fun a => vp (ec a)) % (2 ^ 64)
    let es : (Fin 13 → Nat) → (Finset (Fin 13) → Nat) → Finset (Fin 13) → Nat :=
      fun vc ec a => (ec a + a.sum fun v => ep (vc v)) % (2 ^ 64)
    let v1 : Fin 13 → Nat := fun v => vs v0 e0 v
    let e1 : Finset (Fin 13) → Nat := fun a => es v0 e0 a
    let v2 : Fin 13 → Nat := fun v => vs v1 e1 v
    let e2 : Finset (Fin 13) → Nat := fun a => es v1 e1 a
    let fv : Nat → Nat := fun x => x * x + 161803 * x
    let fe : Nat → Nat := fun x => 3 * (x * x) + 891011 * x
    let s : Nat := (F.biUnion id).card
    (s * 16 + F.card) * (2 ^ 64) +
      (F.card + 13 * s + (Finset.univ.sum fun v => fv (v2 v)) +
        F.sum fun a => fe (e2 a)) % (2 ^ 64)) B

theorem inlineModpolyKey_eq_key (B : Finset (Finset (Fin 13))) :
    inlineModpolyKey B = ModPolyInvariantKey.key B := by
  rfl

#print axioms inlineModpolyKey_eq_key

def inlineKeyIntervalProp (F : Finset (Finset (Fin 13))) (lo hi : Nat) : Prop :=
  let k := (fun F =>
    let I : Fin 13 → Finset (Finset (Fin 13)) := fun v => F.filter fun a => v ∈ a
    let cI : Fin 13 → Nat → Nat := fun v n => ((I v).filter fun a => a.card = n).card
    let v0 : Fin 13 → Nat := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
    let e0 : Finset (Fin 13) → Nat := fun a => a.card
    let vp : Nat → Nat := fun x => x * x + 1234577 * x + 891011
    let ep : Nat → Nat := fun x => x * x + 314159 * x + 271828
    let vs : (Fin 13 → Nat) → (Finset (Fin 13) → Nat) → Fin 13 → Nat :=
      fun vc ec v => (vc v + (I v).sum fun a => vp (ec a)) % (2 ^ 64)
    let es : (Fin 13 → Nat) → (Finset (Fin 13) → Nat) → Finset (Fin 13) → Nat :=
      fun vc ec a => (ec a + a.sum fun v => ep (vc v)) % (2 ^ 64)
    let v1 : Fin 13 → Nat := fun v => vs v0 e0 v
    let e1 : Finset (Fin 13) → Nat := fun a => es v0 e0 a
    let v2 : Fin 13 → Nat := fun v => vs v1 e1 v
    let e2 : Finset (Fin 13) → Nat := fun a => es v1 e1 a
    let fv : Nat → Nat := fun x => x * x + 161803 * x
    let fe : Nat → Nat := fun x => 3 * (x * x) + 891011 * x
    let s : Nat := (F.biUnion id).card
    (s * 16 + F.card) * (2 ^ 64) +
      (F.card + 13 * s + (Finset.univ.sum fun v => fv (v2 v)) +
        F.sum fun a => fe (e2 a)) % (2 ^ 64)) F
  lo ≤ k ∧ k < hi

theorem inlineKeyIntervalProp_unfold (F : Finset (Finset (Fin 13))) (lo hi : Nat) :
    inlineKeyIntervalProp F lo hi ↔
      lo ≤ ModPolyInvariantKey.key F ∧ ModPolyInvariantKey.key F < hi := by
  unfold inlineKeyIntervalProp
  change lo ≤ inlineModpolyKey F ∧ inlineModpolyKey F < hi ↔ _
  rw [inlineModpolyKey_eq_key]
