import ModPolyInvariantKeyClean

def compactModpolyKey (B : Finset (Finset (Fin 13))) : Nat := (fun F =>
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
      F.sum fun a => fe (e2 a)) % (2 ^ 64)) B

theorem compactModpolyKey_eq_key (B : Finset (Finset (Fin 13))) :
    compactModpolyKey B = ModPolyInvariantKey.key B := by
  rfl
