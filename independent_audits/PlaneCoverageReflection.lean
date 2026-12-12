import E19m.PlaneGeometryBridge

namespace E19PlaneCoverageReflection

open E19PlaneGeometry

/-- Lane-local xnor, correct whenever `ones` has the lane bit set. -/
def xnorBit (ones a b : Nat) : Nat := Nat.xor ones (Nat.xor a b)

theorem xnorBit_correct (ones a b lane : Nat) (hones : ones.testBit lane = true) :
    (xnorBit ones a b).testBit lane = true ↔
      (a.testBit lane = true ↔ b.testBit lane = true) := by
  unfold xnorBit
  change ((ones ^^^ (a ^^^ b)).testBit lane = true) ↔ _
  rw [Nat.testBit_xor, Nat.testBit_xor, hones]
  cases ha : a.testBit lane <;> cases hb : b.testBit lane <;> simp

def foldAnd (xs : List α) (f : α → Nat) (init : Nat) : Nat :=
  xs.foldl (fun acc x => Nat.land acc (f x)) init

theorem testBit_foldl_and (xs : List α) (f : α → Nat) (init lane : Nat) :
    (xs.foldl (fun acc x => Nat.land acc (f x)) init).testBit lane =
      (init.testBit lane && xs.all (fun x => (f x).testBit lane)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      rw [List.foldl_cons, ih]
      change (((init &&& f x).testBit lane) && xs.all fun y => (f y).testBit lane) =
        (init.testBit lane && (x :: xs).all fun y => (f y).testBit lane)
      rw [Nat.testBit_land]
      simp [List.all_cons, Bool.and_assoc]

theorem testBit_foldAnd (xs : List α) (f : α → Nat) (init lane : Nat) :
    (foldAnd xs f init).testBit lane =
      (init.testBit lane && xs.all fun x => (f x).testBit lane) := by
  exact testBit_foldl_and xs f init lane

/-- Plane that is true exactly where two vertex-incidence planes represent the same
vertex set. -/
def lineEqPlane (ones : Nat) (a b : Fin 13 → Nat) : Nat :=
  foldAnd vertices13 (fun x => xnorBit ones (a x) (b x)) ones

theorem lineEqPlane_correct (ones : Nat) (a b : Fin 13 → Nat) (lane : Nat)
    (hones : ones.testBit lane = true) :
    (lineEqPlane ones a b).testBit lane = true ↔
      planeSet a lane = planeSet b lane := by
  unfold lineEqPlane
  rw [testBit_foldAnd, hones]
  change (vertices13.all fun x => (xnorBit ones (a x) (b x)).testBit lane) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro h
    ext x
    rw [mem_planeSet, mem_planeSet]
    have hx := h x (List.mem_finRange x)
    exact (xnorBit_correct ones (a x) (b x) lane hones).mp hx
  · intro h x _hx
    apply (xnorBit_correct ones (a x) (b x) lane hones).mpr
    have hx := Finset.ext_iff.mp h x
    rwa [mem_planeSet, mem_planeSet] at hx

/-- Coverage plane: input line `a` is equal to at least one of the output lines. -/
def coveredByPlane (ones : Nat) (a : Fin 13 → Nat) {n : ℕ} (out : Fin n → Fin 13 → Nat) : Nat :=
  foldOr (List.finRange n) (fun j => lineEqPlane ones a (out j))

theorem coveredByPlane_correct (ones : Nat) (a : Fin 13 → Nat) {n : ℕ}
    (out : Fin n → Fin 13 → Nat) (lane : Nat) (hones : ones.testBit lane = true) :
    (coveredByPlane ones a out).testBit lane = true ↔
      ∃ j : Fin n, planeSet a lane = planeSet (out j) lane := by
  unfold coveredByPlane
  rw [testBit_foldOr, List.any_eq_true]
  constructor
  · rintro ⟨j, _hj, hb⟩
    exact ⟨j, (lineEqPlane_correct ones a (out j) lane hones).mp hb⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, List.mem_finRange j, ?_⟩
    exact (lineEqPlane_correct ones a (out j) lane hones).mpr hj

#print axioms xnorBit_correct
#print axioms lineEqPlane_correct
#print axioms coveredByPlane_correct

end E19PlaneCoverageReflection
