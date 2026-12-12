import E19m.PBD6Sat

/-!
Exact-cover terminal semantics for the PBD6 census.
-/

open Finset E19Atomic E19AtomicMask E19PBD6Data E19PBD6Sat

namespace E19PBD6Exact

/-- Every unordered pair of distinct labels is covered by some dual block. -/
def PairComplete (F : Fam) : Prop :=
  ∀ i j : Fin 6, i ≠ j → ∃ q ∈ F, i ∈ q ∧ j ∈ q

def pairCoveredMask (bs : List ℕ) (i j : ℕ) : Bool :=
  bs.any (fun b => b.testBit i && b.testBit j)

def coversAll (bs : List ℕ) : Bool :=
  (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      decide (i = j) || pairCoveredMask bs i j

theorem pairCoveredMask_sound {bs : List ℕ} {i j : ℕ} (hi : i < 6) (hj : j < 6)
    (h : pairCoveredMask bs i j = true) :
    ∃ q ∈ stateOf bs, (⟨i, hi⟩ : Fin 6) ∈ q ∧ (⟨j, hj⟩ : Fin 6) ∈ q := by
  simp only [pairCoveredMask, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨b, hb, hbi, hbj⟩ := h
  refine ⟨decode 6 b, mem_image_of_mem _ (List.mem_toFinset.mpr hb), ?_, ?_⟩
  · simp [decode, hbi]
  · simp [decode, hbj]

theorem pairCoveredMask_complete {bs : List ℕ} {i j : ℕ} (hi : i < 6) (hj : j < 6)
    (h : PairComplete (stateOf bs)) (hij : (⟨i, hi⟩ : Fin 6) ≠ ⟨j, hj⟩) :
    pairCoveredMask bs i j = true := by
  obtain ⟨q, hqstate, hiq, hjq⟩ := h ⟨i, hi⟩ ⟨j, hj⟩ hij
  simp only [stateOf, mem_image, List.mem_toFinset] at hqstate
  obtain ⟨b, hb, rfl⟩ := hqstate
  simp only [pairCoveredMask, List.any_eq_true, Bool.and_eq_true]
  exact ⟨b, hb, by simpa [decode] using hiq, by simpa [decode] using hjq⟩

theorem coversAll_sound {bs : List ℕ} (h : coversAll bs = true) : PairComplete (stateOf bs) := by
  intro i j hij
  simp only [coversAll, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  have hi := h i.val i.isLt j.val j.isLt
  have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
  have hb : pairCoveredMask bs i.val j.val = true := by
    rcases hi with heq | hb
    · exact absurd heq hne
    · exact hb
  obtain ⟨q, hq, hiq, hjq⟩ := pairCoveredMask_sound i.isLt j.isLt hb
  exact ⟨q, hq, hiq, hjq⟩

theorem coversAll_complete {bs : List ℕ} (h : PairComplete (stateOf bs)) : coversAll bs = true := by
  simp only [coversAll, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  intro i hi j hj
  by_cases heq : i = j
  · exact Or.inl heq
  · right
    have hij : (⟨i, hi⟩ : Fin 6) ≠ ⟨j, hj⟩ := fun hfin => heq (congrArg Fin.val hfin)
    exact pairCoveredMask_complete hi hj h hij

theorem pairComplete_img (e : Fin 6 ≃ Fin 6) {W : Fam}
    (h : PairComplete W) : PairComplete (img e W) := by
  intro i j hij
  have hij' : e.symm i ≠ e.symm j := by
    intro heq
    exact hij (by simpa using congrArg e heq)
  obtain ⟨q, hq, hiq, hjq⟩ := h (e.symm i) (e.symm j) hij'
  refine ⟨q.map e.toEmbedding, mem_image_of_mem _ hq, ?_, ?_⟩
  · exact mem_map.mpr ⟨e.symm i, hiq, by simp⟩
  · exact mem_map.mpr ⟨e.symm j, hjq, by simp⟩

/-- The Boolean terminal test agrees exactly with the ten canonical exact-cover rows. -/
def exactRowsOK (nodes : List (List ℕ)) (exactIdx : List ℕ) : Bool :=
  (List.range nodes.length).all fun i =>
    coversAll (nodes.getD i []) == decide (i ∈ exactIdx)

theorem exactRowsOK_sound {nodes : List (List ℕ)} {exactIdx : List ℕ}
    (h : exactRowsOK nodes exactIdx = true) {i : ℕ} (hi : i < nodes.length)
    (hc : coversAll (nodes.getD i []) = true) : i ∈ exactIdx := by
  simp only [exactRowsOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have := h i hi
  rw [hc] at this
  simpa using this

end E19PBD6Exact
