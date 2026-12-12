# Erdos19 round3 minimum-parent key specification

## key3 lambda (verbatim Lean)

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

## minimum-parent endpoint template

```text
-- Exact shard-premise shape prototype: LeafMinParentShapeTest.lean.
-- Production replacement: substitute real endpoints LO/HI for dummy 0/1 in
--   (∃ x, M G x ∧ (∀ y, M G y → key (G.erase x) ≤ key (G.erase y)) ∧
--     LO ≤ key (G.erase x) ∧ key (G.erase x) < HI)
-- q H z = (H.filter fun m => m ≠ z ∧ (m ∩ z).Nonempty).card
-- M H x = x∈H ∧ (∀m∈H,m.card≤x.card) ∧ (∀m∈H,m.card=x.card→q H m≤q H x)
-- V = line sizes 3..5, pairwise intersections ≤1, choose-cost ≤23
-- D = 6≤card≤11 and support card=12
-- Export = finite orbit catalog T covering every V∧D G whose minimum maximal-parent key lies in [LO,HI).
```

## minimum witness signatures (verbatim Lean)

```lean
def MinParentWitness (key : Fam → Nat) (G : Fam) (x : Finset (Fin 13)) : Prop :=
  MaximalSI G x ∧ ∀ y, MaximalSI G y → key (G.erase x) ≤ key (G.erase y)

theorem exists_minParentWitness (key0 : Fam → Nat) (G : Fam) (hne : G.Nonempty) :
    ∃ x, MinParentWitness key0 G x
```

## round3 scalar spec

```text
modpoly-r3-w64:v0(v)=deg(v)+12*c3(v)+144*c4(v)+1728*c5(v);e0(a)=card(a);vs(vc,ec,v)=(vc(v)+Σ_{a∋v}(ec(a)^2+1234577*ec(a)+891011))%2^64;es(vc,ec,a)=(ec(a)+Σ_{v∈a}(vc(v)^2+314159*vc(v)+271828))%2^64;(v1,e1)=sync(v0,e0),(v2,e2)=sync(v1,e1),(v3,e3)=sync(v2,e2);s=card(biUnion id F);low=(card(F)+13*s+Σ_v(v3(v)^2+161803*v3(v))+Σ_{a∈F}(3*e3(a)^2+891011*e3(a)))%2^64;key3(F)=(s*16+card(F))*2^64+low
```
