import E19m.PlaneGeometryBridge

/-!
# Reflection of derived terminal pair-activity planes

The production terminal validator does not trust an active-pair payload.  It derives, for a
pair `(u,v)`, whether any large row contains both endpoints.  The active plane is then the
width-masked complement of that coverage plane.  These theorems give the lane-local semantics
of that construction.
-/

namespace E19TerminalDerivedActiveReflection

open E19PlaneGeometry

/-- Lane-parallel plane that is set exactly where some row contains both endpoints. -/
def pairCoverPlane {n : ℕ} (rowplanes : Fin n → Fin 13 → Nat) (u v : Fin 13) : Nat :=
  foldOr (List.finRange n) fun i => Nat.land (rowplanes i u) (rowplanes i v)

theorem pairCoverPlane_correct {n : ℕ} (rowplanes : Fin n → Fin 13 → Nat)
    (u v : Fin 13) (lane : Nat) :
    (pairCoverPlane rowplanes u v).testBit lane = true ↔
      ∃ i : Fin n, u ∈ planeSet (rowplanes i) lane ∧ v ∈ planeSet (rowplanes i) lane := by
  unfold pairCoverPlane
  rw [testBit_foldOr, List.any_eq_true]
  constructor
  · rintro ⟨i,_hi,hb⟩
    refine ⟨i,?_⟩
    change (((rowplanes i u) &&& (rowplanes i v)).testBit lane = true) at hb
    rw [Nat.testBit_land] at hb
    have hboth := Bool.and_eq_true_iff.mp hb
    rw [mem_planeSet, mem_planeSet]
    exact hboth
  · rintro ⟨i,hu,hv⟩
    refine ⟨i,List.mem_finRange i,?_⟩
    rw [mem_planeSet] at hu hv
    change (((rowplanes i u) &&& (rowplanes i v)).testBit lane = true)
    rw [Nat.testBit_land]
    exact Bool.and_eq_true_iff.mpr ⟨hu,hv⟩

/-- Width-masked complement of pair coverage.  `full` is the leaf-lane mask. -/
def pairActivePlane {n : ℕ} (full : Nat) (rowplanes : Fin n → Fin 13 → Nat)
    (u v : Fin 13) : Nat :=
  full ^^^ pairCoverPlane rowplanes u v

theorem pairActivePlane_correct {n : ℕ} (full : Nat)
    (rowplanes : Fin n → Fin 13 → Nat) (u v : Fin 13) (lane : Nat)
    (hfull : full.testBit lane = true) :
    (pairActivePlane full rowplanes u v).testBit lane = true ↔
      ¬ ∃ i : Fin n, u ∈ planeSet (rowplanes i) lane ∧ v ∈ planeSet (rowplanes i) lane := by
  unfold pairActivePlane
  rw [Nat.testBit_xor, hfull]
  constructor
  · intro hactive hexists
    have hcovtrue : (pairCoverPlane rowplanes u v).testBit lane = true :=
      (pairCoverPlane_correct rowplanes u v lane).mpr hexists
    rw [hcovtrue] at hactive
    simp at hactive
  · intro hno
    have hcovfalse : (pairCoverPlane rowplanes u v).testBit lane = false := by
      cases hc : (pairCoverPlane rowplanes u v).testBit lane
      · rfl
      · have hexists := (pairCoverPlane_correct rowplanes u v lane).mp hc
        exact False.elim (hno hexists)
    rw [hcovfalse]
    simp

#print axioms pairCoverPlane_correct
#print axioms pairActivePlane_correct

end E19TerminalDerivedActiveReflection
