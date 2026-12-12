import E19m.SplitUnionBridge

/-!
Fixed-slot coloring certificates.

Unlike `completeBlocks`, the fixed-slot layout reserves every possible object position:
up to 11 large-line slots followed by all 78 pair slots.  Inactive large slots are
zero masks.  This layout is less efficient for scalar validation but is the natural
input layout for lane-parallel/bitplane validation.
-/

namespace E19Split

open E19AtomicMask

def padLargeSlots (large : List Nat) : List Nat :=
  large ++ List.replicate (11 - large.length) 0

def allPairMasks (n : Nat) : List Nat :=
  (pairIndicesX n).map pairMask

def fixedPairSlots (blocks : List Nat) : List Nat :=
  (pairIndicesX 13).map fun ij =>
    let p := pairMask ij
    if coverCount blocks p = 0 then p else 0

def fixedCompletionSlots (large : List Nat) : List Nat :=
  padLargeSlots large ++ fixedPairSlots large

def fixedSlotCertificateOK (large : List Nat) (packed : Nat) : Bool :=
  decide (large.length ≤ 11) &&
    unionColorCertificateOK 13 (fixedCompletionSlots large) packed

theorem mem_implicitPairBlocks_mem_allPairMasks {n : Nat} {blocks : List Nat} {p : Nat}
    (h : p ∈ implicitPairBlocks n blocks) :
    p ∈ allPairMasks n := by
  rw [implicitPairBlocks, List.mem_filterMap] at h
  obtain ⟨ij, hij, hout⟩ := h
  by_cases hcov : coverCount blocks (pairMask ij) = 0
  · simp [hcov] at hout
    subst p
    exact List.mem_map.mpr ⟨ij, hij, rfl⟩
  · simp [hcov] at hout

theorem mem_implicitPairBlocks_mem_fixedPairSlots {blocks : List Nat} {p : Nat}
    (h : p ∈ implicitPairBlocks 13 blocks) :
    p ∈ fixedPairSlots blocks := by
  rw [implicitPairBlocks, List.mem_filterMap] at h
  obtain ⟨ij, hij, hout⟩ := h
  by_cases hcov : coverCount blocks (pairMask ij) = 0
  · simp [hcov] at hout
    subst p
    rw [fixedPairSlots]
    refine List.mem_map.mpr ⟨ij, hij, ?_⟩
    simp [hcov]
  · simp [hcov] at hout

theorem mem_fixedCompletionSlots_of_mem_completeBlocks {large : List Nat} {p : Nat}
    (h : p ∈ completeBlocks 13 large) :
    p ∈ fixedCompletionSlots large := by
  rw [completeBlocks, List.mem_append] at h
  rw [fixedCompletionSlots, List.mem_append]
  rcases h with hl | hi
  · exact Or.inl (List.mem_append_left _ hl)
  · exact Or.inr (mem_implicitPairBlocks_mem_fixedPairSlots hi)

theorem proper_coloring_completeBlocks_of_fixedSlotCertificateOK
    {large : List Nat} {packed : Nat}
    (hrow : fixedSlotCertificateOK large packed = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  simp only [fixedSlotCertificateOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨hlen, hfixed⟩ := hrow
  obtain ⟨c, hc⟩ := proper_coloring_of_unionColorCertificateOK (blocks := fixedCompletionSlots large) hfixed
  refine ⟨c, ?_⟩
  intro A B hA hB hne hmeet
  apply hc A B ?_ ?_ hne hmeet
  · rw [Finset.mem_image]
    rw [Finset.mem_image] at hA
    obtain ⟨u, hu, rfl⟩ := hA
    exact ⟨u, List.mem_toFinset.mpr (mem_fixedCompletionSlots_of_mem_completeBlocks (List.mem_toFinset.mp hu)), rfl⟩
  · rw [Finset.mem_image]
    rw [Finset.mem_image] at hB
    obtain ⟨u, hu, rfl⟩ := hB
    exact ⟨u, List.mem_toFinset.mpr (mem_fixedCompletionSlots_of_mem_completeBlocks (List.mem_toFinset.mp hu)), rfl⟩

#print axioms proper_coloring_completeBlocks_of_fixedSlotCertificateOK

end E19Split
