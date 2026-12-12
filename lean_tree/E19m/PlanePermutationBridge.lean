import E19m.PlaneGeometryBridge

namespace E19PlanePermutationBridge

open E19PlaneGeometry

/-- Lane-wise equality planes for a vertex permutation: at each lane, `peq x y`
is true exactly when the semantic permutation sends `x` to `y`. -/
def PermPlanesAt (peq : Fin 13 → Fin 13 → Nat) (lane : Nat) (e : Fin 13 ≃ Fin 13) : Prop :=
  ∀ x y : Fin 13, (peq x y).testBit lane = true ↔ e x = y

/-- Bitplane image of one line under a permutation.  At output vertex `y`, OR all
input vertices `x` whose permutation image is `y`. -/
def imageLinePlane (line : Fin 13 → Nat) (peq : Fin 13 → Fin 13 → Nat) (y : Fin 13) : Nat :=
  foldOr vertices13 (fun x => Nat.land (line x) (peq x y))

theorem testBit_imageLinePlane (line : Fin 13 → Nat) (peq : Fin 13 → Fin 13 → Nat)
    (y : Fin 13) (lane : Nat) :
    (imageLinePlane line peq y).testBit lane = true ↔
      ∃ x : Fin 13, (line x).testBit lane = true ∧ (peq x y).testBit lane = true := by
  unfold imageLinePlane
  rw [testBit_foldOr, List.any_eq_true]
  constructor
  · rintro ⟨x, _hx, hb⟩
    refine ⟨x, ?_⟩
    change ((line x &&& peq x y).testBit lane = true) at hb
    rw [Nat.testBit_land] at hb
    exact Bool.and_eq_true_iff.mp hb
  · rintro ⟨x, hl, hp⟩
    refine ⟨x, List.mem_finRange x, ?_⟩
    change ((line x &&& peq x y).testBit lane) = true
    rw [Nat.testBit_land]
    exact Bool.and_eq_true_iff.mpr ⟨hl,hp⟩

/-- Lane-level correctness of the bitplane image: decoding the image planes gives
exactly the Finset image of the decoded input line. -/
theorem planeSet_imageLinePlane (line : Fin 13 → Nat) (peq : Fin 13 → Fin 13 → Nat)
    (lane : Nat) (e : Fin 13 ≃ Fin 13) (hperm : PermPlanesAt peq lane e) (y : Fin 13) :
    y ∈ planeSet (imageLinePlane line peq · ) lane ↔
      y ∈ (planeSet line lane).map e.toEmbedding := by
  rw [mem_planeSet]
  rw [testBit_imageLinePlane]
  constructor
  · rintro ⟨x, hxl, hxp⟩
    rw [Finset.mem_map]
    refine ⟨x, ?_, ?_⟩
    · rw [mem_planeSet]; exact hxl
    · exact (hperm x y).mp hxp
  · intro hy
    rw [Finset.mem_map] at hy
    rcases hy with ⟨x, hxl, hxy⟩
    refine ⟨x, ?_, ?_⟩
    · rw [mem_planeSet] at hxl; exact hxl
    · exact (hperm x y).mpr hxy

/-- Set-level form: the decoded output vertex set is exactly the semantic map. -/
theorem planeSet_imageLinePlane_eq (line : Fin 13 → Nat) (peq : Fin 13 → Fin 13 → Nat)
    (lane : Nat) (e : Fin 13 ≃ Fin 13) (hperm : PermPlanesAt peq lane e) :
    planeSet (imageLinePlane line peq · ) lane =
      (planeSet line lane).map e.toEmbedding := by
  ext y
  exact planeSet_imageLinePlane line peq lane e hperm y

#print axioms planeSet_imageLinePlane_eq

end E19PlanePermutationBridge
