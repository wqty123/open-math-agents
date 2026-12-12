import E19m.PlaneGeometryBridge

open E19PlaneGeometry

namespace E19FamilyInsertCoverageBridge

def familyAt (lines : Fin n → Fin 13 → Nat) (lane : Nat) : Finset (Finset (Fin 13)) :=
  Finset.univ.image fun i => planeSet (lines i) lane

/-- Abstract unordered coverage characterization of a definition edge.
No sorting, canonicalization, or duplicate-free assumption is used: if every parent row
occurs in the child, the candidate occurs in the child, and every child row is either a
parent row or the candidate, then the child family is exactly the insertion family. -/
theorem familyAt_eq_insert_of_coverage {n m : ℕ}
    (inp : Fin n → Fin 13 → Nat) (cand : Fin 13 → Nat)
    (out : Fin m → Fin 13 → Nat) (lane : Nat)
    (hparent : ∀ i : Fin n, ∃ j : Fin m,
      planeSet (out j) lane = planeSet (inp i) lane)
    (hcand : ∃ j : Fin m,
      planeSet (out j) lane = planeSet cand lane)
    (hbwd : ∀ j : Fin m,
      (∃ i : Fin n,
        planeSet (out j) lane = planeSet (inp i) lane) ∨
      planeSet (out j) lane = planeSet cand lane) :
    familyAt out lane = insert (planeSet cand lane) (familyAt inp lane) := by
  unfold familyAt
  ext L
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨j, hjL⟩
    rcases hbwd j with hi|hc
    · rcases hi with ⟨i,hij⟩
      right
      refine ⟨i, ?_⟩
      rw [← hjL, hij]
    · left
      rw [← hjL, hc]
  · intro h
    cases h with
    | inl hcL =>
        rcases hcand with ⟨j,hj⟩
        refine ⟨j, ?_⟩
        exact hj.trans hcL.symm
    | inr hpL =>
        rcases hpL with ⟨i,hiL⟩
        rcases hparent i with ⟨j,hij⟩
        refine ⟨j, ?_⟩
        exact hij.trans hiL

#print axioms familyAt_eq_insert_of_coverage

end E19FamilyInsertCoverageBridge
