import E19m.PlaneGeometryBridge

namespace E19UnorderedFamilyImageBridge

open E19PlaneGeometry

abbrev Fam := Finset (Finset (Fin 13))

def familyAt {n : ℕ} (lines : Fin n → Fin 13 → Nat) (lane : Nat) : Fam :=
  Finset.image (fun i => planeSet (lines i) lane) Finset.univ

def img (e : Fin 13 ≃ Fin 13) (W : Fam) : Fam :=
  W.image (Finset.map e.toEmbedding)

/-- If every input row's decoded line occurs among output rows and conversely, then the
finite unordered families represented by the rows are equal.  No row ordering, sorting
network, or duplicate-freeness is needed. -/
theorem familyAt_eq_of_bcover {n : ℕ}
    (inp out : Fin n → Fin 13 → Nat) (lane : Nat)
    (hforward : ∀ i : Fin n, ∃ j : Fin n,
      planeSet (out j) lane = planeSet (inp i) lane)
    (hbackward : ∀ j : Fin n, ∃ i : Fin n,
      planeSet (out j) lane = planeSet (inp i) lane) :
    familyAt out lane = familyAt inp lane := by
  ext B
  unfold familyAt
  constructor
  · intro hB
    rw [Finset.mem_image] at hB ⊢
    rcases hB with ⟨j, _hj, rfl⟩
    obtain ⟨i,hi⟩ := hbackward j
    exact ⟨i, Finset.mem_univ i, hi.symm⟩
  · intro hB
    rw [Finset.mem_image] at hB ⊢
    rcases hB with ⟨i, _hi, rfl⟩
    obtain ⟨j,hj⟩ := hforward i
    exact ⟨j, Finset.mem_univ j, hj⟩


/-- Image-family version.  If each output row exactly matches the permuted image of an
input row and vice versa, the represented unordered child family is exactly `img e` of
the represented input family. -/
theorem familyAt_eq_img_of_bcover {n : ℕ}
    (inp out : Fin n → Fin 13 → Nat) (lane : Nat) (e : Fin 13 ≃ Fin 13)
    (hforward : ∀ i : Fin n, ∃ j : Fin n,
      planeSet (out j) lane = (planeSet (inp i) lane).map e.toEmbedding)
    (hbackward : ∀ j : Fin n, ∃ i : Fin n,
      planeSet (out j) lane = (planeSet (inp i) lane).map e.toEmbedding) :
    familyAt out lane = img e (familyAt inp lane) := by
  ext B
  unfold familyAt img
  constructor
  · intro hB
    rw [Finset.mem_image] at hB
    rcases hB with ⟨j, _hj, hj⟩
    obtain ⟨i,hi⟩ := hbackward j
    rw [Finset.mem_image]
    refine ⟨planeSet (inp i) lane, ?_, ?_⟩
    · rw [Finset.mem_image]
      exact ⟨i, Finset.mem_univ i, rfl⟩
    · exact hi.symm.trans hj
  · intro hB
    rw [Finset.mem_image] at hB
    rcases hB with ⟨A, hA, hBA⟩
    rw [Finset.mem_image] at hA
    rcases hA with ⟨i, _hi, hiA⟩
    obtain ⟨j,hj⟩ := hforward i
    rw [Finset.mem_image]
    refine ⟨j, Finset.mem_univ j, ?_⟩
    rw [← hiA] at hBA
    exact hj.trans hBA

/-- Rowwise exact permutation transport is a degenerate but important case of the
unordered bidirectional cover.  It needs no row sorting, duplicate-freeness, or active-row
side condition: the row index itself is the alignment. -/
theorem familyAt_eq_img_of_rowwise {n : ℕ}
    (inp out : Fin n → Fin 13 → Nat) (lane : Nat) (e : Fin 13 ≃ Fin 13)
    (h : ∀ i : Fin n,
      planeSet (out i) lane = (planeSet (inp i) lane).map e.toEmbedding) :
    familyAt out lane = img e (familyAt inp lane) := by
  apply familyAt_eq_img_of_bcover inp out lane e
  · intro i
    exact ⟨i, h i⟩
  · intro j
    exact ⟨j, h j⟩


#print axioms familyAt_eq_of_bcover
#print axioms familyAt_eq_img_of_rowwise
#print axioms familyAt_eq_img_of_bcover

end E19UnorderedFamilyImageBridge
