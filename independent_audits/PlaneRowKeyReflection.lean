import StateKeyFamilyReflection_fixed
import ReferenceLaneCoverageActiveBridge

namespace PlaneRowKeyReflection

open StateKeyCore StateKeyFamilyReflection
open E19PlaneGeometry E19UnorderedFamilyImageBridge E19ReferenceLaneCoverageActiveBridge
open E19AtomicMask

/-- Gather the thirteen lane bits of one row's vertex planes into a scalar 13-bit row mask. -/
def gatherPlaneMask (planes : Fin 13 → Nat) (lane : Nat) : Nat :=
  foldOr vertices13 fun x =>
    if (planes x).testBit lane then Nat.shiftLeft 1 x.val else 0

theorem testBit_one_shiftLeft_eq (d j : Nat) :
    (Nat.shiftLeft 1 d).testBit j = decide (j = d) := by
  change ((1 <<< d).testBit j) = decide (j = d)
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp [eq_comm]

theorem testBit_gatherPlaneMask (planes : Fin 13 → Nat) (lane : Nat) (j : Fin 13) :
    (gatherPlaneMask planes lane).testBit j.val = (planes j).testBit lane := by
  unfold gatherPlaneMask
  rw [testBit_foldOr]
  by_cases hj : (planes j).testBit lane = true
  · rw [hj]
    rw [List.any_eq_true]
    refine ⟨j, List.mem_finRange j, ?_⟩
    rw [if_pos hj, testBit_one_shiftLeft_eq]
    simp
  · have hjfalse : (planes j).testBit lane = false := Bool.eq_false_of_not_eq_true hj
    rw [hjfalse]
    apply Bool.eq_false_of_not_eq_true
    intro hany
    rw [List.any_eq_true] at hany
    rcases hany with ⟨x, _hx, hbit⟩
    by_cases hxbit : (planes x).testBit lane = true
    · rw [if_pos hxbit, testBit_one_shiftLeft_eq] at hbit
      have hjx : j.val = x.val := by
        simpa [decide_eq_true_eq] using hbit
      have hxj : x = j := Fin.ext hjx.symm
      rw [← hxj] at hjfalse
      rw [hxbit] at hjfalse
      contradiction
    · rw [if_neg hxbit] at hbit
      simp at hbit

theorem decode_gatherPlaneMask (planes : Fin 13 → Nat) (lane : Nat) :
    decode 13 (gatherPlaneMask planes lane) = planeSet planes lane := by
  ext x
  unfold decode planeSet
  simp [testBit_gatherPlaneMask]


theorem testBit_gatherPlaneMask_high (planes : Fin 13 → Nat) (lane i : Nat)
    (hi : 13 ≤ i) :
    (gatherPlaneMask planes lane).testBit i = false := by
  apply Bool.eq_false_of_not_eq_true
  intro hbit
  unfold gatherPlaneMask at hbit
  rw [testBit_foldOr, List.any_eq_true] at hbit
  rcases hbit with ⟨x, _hx, hb⟩
  by_cases hxbit : (planes x).testBit lane = true
  · rw [if_pos hxbit, testBit_one_shiftLeft_eq] at hb
    have hix : i = x.val := by
      simpa [decide_eq_true_eq] using hb
    have hxlt : x.val < 13 := x.isLt
    omega
  · rw [if_neg hxbit] at hb
    simp at hb

/-- Scalar active-row masks at one lane, preserving row-slot order and dropping zero padding. -/
def activeRowMasksAt {n : ℕ} (lines : Fin n → Fin 13 → Nat) (lane : Nat) : List Nat :=
  ((List.finRange n).map fun i => gatherPlaneMask (lines i) lane).filter fun m => m != 0

theorem gatherPlaneMask_ne_zero_iff_planeSet_nonempty
    (planes : Fin 13 → Nat) (lane : Nat) :
    gatherPlaneMask planes lane ≠ 0 ↔ planeSet planes lane ≠ ∅ := by
  constructor
  · intro hm hempty
    apply hm
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 13
    · have hx : (planes ⟨i,hi⟩).testBit lane = false := by
        by_contra hb
        have hbtrue : (planes ⟨i,hi⟩).testBit lane = true := Bool.eq_true_of_not_eq_false hb
        have hxmem : (⟨i,hi⟩ : Fin 13) ∈ planeSet planes lane := by
          rw [mem_planeSet]
          exact hbtrue
        rw [hempty] at hxmem
        contradiction
      have hgatherfalse : (gatherPlaneMask planes lane).testBit i = false := by
        calc (gatherPlaneMask planes lane).testBit i
            = (planes ⟨i,hi⟩).testBit lane := by
                simpa using testBit_gatherPlaneMask planes lane ⟨i,hi⟩
          _ = false := hx
      simpa using hgatherfalse
    · simpa using testBit_gatherPlaneMask_high planes lane i (Nat.le_of_not_gt hi)
  · intro hne hzero
    have hnempty : (planeSet planes lane).Nonempty := Finset.nonempty_of_ne_empty hne
    rcases hnempty with ⟨x,hx⟩
    have hp : (planes x).testBit lane = true := by
      rw [← mem_planeSet planes lane x]
      exact hx
    have hb := testBit_gatherPlaneMask planes lane x
    rw [hzero] at hb
    simp [hp] at hb



theorem gatherPlaneMask_lt_8192 (planes : Fin 13 → Nat) (lane : Nat) :
    gatherPlaneMask planes lane < 8192 := by
  change gatherPlaneMask planes lane < 2 ^ 13
  exact Nat.lt_pow_two_of_testBit (gatherPlaneMask planes lane) fun i hi =>
    testBit_gatherPlaneMask_high planes lane i hi

/-- The scalar active-row masks gathered from planes represent exactly the active unordered family. -/
theorem keyFamily_activeRowMasksAt_eq_activeFamilyAt {n : ℕ}
    (lines : Fin n → Fin 13 → Nat) (lane : Nat) :
    keyFamily (activeRowMasksAt lines lane) = activeFamilyAt lines lane := by
  ext A
  unfold keyFamily activeRowMasksAt activeFamilyAt familyAt
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, List.mem_map,
    List.mem_finRange, Finset.mem_erase]
  constructor
  · intro h
    rcases h with ⟨m, hm, hdec⟩
    rcases hm with ⟨hmmap, hmne⟩
    rcases hmmap with ⟨i, _hi, rfl⟩
    have hline : decode 13 (gatherPlaneMask (lines i) lane) = planeSet (lines i) lane :=
      decode_gatherPlaneMask (lines i) lane
    have hnonzero : gatherPlaneMask (lines i) lane ≠ 0 := bne_iff_ne.mp hmne
    have hne : planeSet (lines i) lane ≠ ∅ :=
      (gatherPlaneMask_ne_zero_iff_planeSet_nonempty (lines i) lane).mp hnonzero
    constructor
    · rw [← hdec, hline]
      exact hne
    · refine ⟨i, Finset.mem_univ i, ?_⟩
      rw [← hdec, hline]
  · intro h
    rcases h with ⟨hne, i, _hi, hAi⟩
    refine ⟨gatherPlaneMask (lines i) lane, ?_, ?_⟩
    · constructor
      · exact ⟨i, trivial, rfl⟩
      · apply bne_iff_ne.mpr
        apply (gatherPlaneMask_ne_zero_iff_planeSet_nonempty (lines i) lane).mpr
        rw [hAi]
        exact hne
    · rw [decode_gatherPlaneMask]
      exact hAi

#print axioms keyFamily_activeRowMasksAt_eq_activeFamilyAt



/-- Canonical state key extracted directly from lane bitplanes. -/
def laneStateKey {n : ℕ} (lines : Fin n → Fin 13 → Nat) (lane : Nat) : Nat :=
  encodeState (activeRowMasksAt lines lane)

theorem activeRowMasksAt_length_le {n : ℕ} (lines : Fin n → Fin 13 → Nat) (lane : Nat) :
    (activeRowMasksAt lines lane).length ≤ n := by
  unfold activeRowMasksAt
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem activeRowMasksAt_masks_lt {n : ℕ} (lines : Fin n → Fin 13 → Nat) (lane : Nat) :
    ∀ m ∈ activeRowMasksAt lines lane, m < BASE := by
  intro m hm
  unfold activeRowMasksAt at hm
  rw [List.mem_filter, List.mem_map] at hm
  rcases hm.1 with ⟨i, _hi, rfl⟩
  exact gatherPlaneMask_lt_8192 (lines i) lane

theorem activeRowMasksAt_masks_ne_zero {n : ℕ} (lines : Fin n → Fin 13 → Nat) (lane : Nat) :
    ∀ m ∈ activeRowMasksAt lines lane, m ≠ 0 := by
  intro m hm
  unfold activeRowMasksAt at hm
  rw [List.mem_filter] at hm
  exact bne_iff_ne.mp hm.2

/-- Lane-bitplane state keys are exact canonical identities of active unordered families.

The sortedness hypotheses are production canonicalization obligations.  They are not
needed for soundness of key equality, but they are what makes the key independent of
row-slot ordering and therefore complete as a family identity. -/
theorem laneStateKey_eq_iff_activeFamilyAt_eq {n : ℕ}
    (lines₁ lines₂ : Fin n → Fin 13 → Nat) (lane₁ lane₂ : Nat) (hn : n ≤ 11)
    (hs₁ : (activeRowMasksAt lines₁ lane₁).SortedLT)
    (hs₂ : (activeRowMasksAt lines₂ lane₂).SortedLT) :
    laneStateKey lines₁ lane₁ = laneStateKey lines₂ lane₂ ↔
      activeFamilyAt lines₁ lane₁ = activeFamilyAt lines₂ lane₂ := by
  unfold laneStateKey
  have hl₁ : (activeRowMasksAt lines₁ lane₁).length ≤ SLOTS := by
    exact Nat.le_trans (activeRowMasksAt_length_le lines₁ lane₁) hn
  have hl₂ : (activeRowMasksAt lines₂ lane₂).length ≤ SLOTS := by
    exact Nat.le_trans (activeRowMasksAt_length_le lines₂ lane₂) hn
  rw [encodeState_eq_iff_keyFamily_eq hs₁ hs₂ hl₁ hl₂
    (activeRowMasksAt_masks_lt lines₁ lane₁) (activeRowMasksAt_masks_lt lines₂ lane₂)
    (activeRowMasksAt_masks_ne_zero lines₁ lane₁) (activeRowMasksAt_masks_ne_zero lines₂ lane₂)]
  rw [keyFamily_activeRowMasksAt_eq_activeFamilyAt lines₁ lane₁]
  rw [keyFamily_activeRowMasksAt_eq_activeFamilyAt lines₂ lane₂]

#print axioms laneStateKey_eq_iff_activeFamilyAt_eq



/-- Decode a fixed-width state key as an unordered row family. -/
def familyOfStateKey (key : Nat) : Finset (Finset (Fin 13)) :=
  keyFamily (activeRowsOfKey key)

/-- The key extracted from lane planes decodes back to exactly the lane's active family.
This direction needs no row sorting: the encoding preserves the row-slot order. -/
theorem familyOfStateKey_laneStateKey {n : ℕ}
    (lines : Fin n → Fin 13 → Nat) (lane : Nat) (hn : n ≤ 11) :
    familyOfStateKey (laneStateKey lines lane) = activeFamilyAt lines lane := by
  unfold familyOfStateKey laneStateKey
  have hlen : (activeRowMasksAt lines lane).length ≤ SLOTS := by
    exact Nat.le_trans (activeRowMasksAt_length_le lines lane) hn
  rw [activeRowsOfKey_encodeState (activeRowMasksAt lines lane) hlen
    (activeRowMasksAt_masks_lt lines lane) (activeRowMasksAt_masks_ne_zero lines lane)]
  exact keyFamily_activeRowMasksAt_eq_activeFamilyAt lines lane

#print axioms familyOfStateKey_laneStateKey


end PlaneRowKeyReflection
