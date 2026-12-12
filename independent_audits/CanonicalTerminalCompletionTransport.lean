import ExactH4CompletionReconstruction
import FiniteH4MasterIntegration
import E19m.ValidBlocksBitsReflection

open Finset E19Atomic E19AtomicMask E19Split
namespace CanonicalTerminalCompletionTransport

theorem pairIndicesX_spec {n i j : ℕ} (h : (i,j) ∈ pairIndicesX n) :
    i < j ∧ j < n := by
  unfold pairIndicesX at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_range'] at h
  obtain ⟨a,ha,b,hb,hab⟩ := h
  obtain ⟨c,hc,rfl⟩ := hb
  injection hab with hia hbj
  subst_vars
  omega

theorem card_decode_pairMask_of_mem_pairIndicesX {n i j : ℕ}
    (hmem : (i,j) ∈ pairIndicesX n) :
    (decode n (pairMask (i,j))).card = 2 := by
  obtain ⟨hij,hj⟩ := pairIndicesX_spec hmem
  have hi : i < n := lt_trans hij hj
  have hbi : bit i < 2^n := by
    unfold bit
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by norm_num) hi
  have hbj : bit j < 2^n := by
    unfold bit
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by norm_num) hj
  have hlt : pairMask (i,j) < 2^n := Nat.or_lt_two_pow hbi hbj
  have hen : encode (decode n (pairMask (i,j))) = pairMask (i,j) := encode_decode hlt
  let fi : Fin n := ⟨i,hi⟩
  let fj : Fin n := ⟨j,hj⟩
  have hfij : fi < fj := hij
  have hen' : encode (decode n (pairMask (i,j))) = 2^fi.val ||| 2^fj.val := by
    rw [hen]
    unfold pairMask bit
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
  exact (pair_mask_iff (decode n (pairMask (i,j)))).mpr ⟨fi,fj,hfij,hen'⟩

theorem card_decode_of_mem_implicitPairBlocks {n p : ℕ} {blocks : List ℕ}
    (hmem : p ∈ implicitPairBlocks n blocks) :
    (decode n p).card = 2 := by
  rw [implicitPairBlocks, List.mem_filterMap] at hmem
  obtain ⟨ij,hij,hout⟩ := hmem
  by_cases hz : coverCount blocks (pairMask ij) = 0
  · simp [hz] at hout
    subst p
    exact card_decode_pairMask_of_mem_pairIndicesX hij
  · simp [hz] at hout

theorem largeBlocks_decoded_completeBlocks_eq {n : ℕ} {bs : List ℕ}
    (hlarge : ∀ m ∈ bs, 3 ≤ (decode n m).card) :
    Order8LowcliqueOMAAdapter.largeBlocks
      ((completeBlocks n bs).toFinset.image (decode n)) =
      bs.toFinset.image (decode n) := by
  unfold Order8LowcliqueOMAAdapter.largeBlocks
  ext A
  constructor
  · intro hA
    rw [Finset.mem_filter] at hA
    obtain ⟨hcomp,hcard⟩ := hA
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hcomp
    rw [List.mem_toFinset, completeBlocks, List.mem_append] at hm
    rcases hm with hm | hm
    · exact Finset.mem_image.mpr ⟨m,List.mem_toFinset.mpr hm,rfl⟩
    · have h2 := card_decode_of_mem_implicitPairBlocks (n:=n) (blocks:=bs) hm
      omega
  · intro hA
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hA
    rw [Finset.mem_filter]
    constructor
    · apply Finset.mem_image.mpr
      refine ⟨m,?_,rfl⟩
      rw [List.mem_toFinset, completeBlocks, List.mem_append]
      exact Or.inl (List.mem_toFinset.mp hm)
    · exact hlarge m (List.mem_toFinset.mp hm)

theorem largeBlocks_image_eq_image_largeBlocks {n : ℕ}
    (W : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n) :
    Order8LowcliqueOMAAdapter.largeBlocks (W.image (Finset.map e.toEmbedding)) =
      (Order8LowcliqueOMAAdapter.largeBlocks W).image (Finset.map e.toEmbedding) := by
  unfold Order8LowcliqueOMAAdapter.largeBlocks
  ext A
  constructor
  · intro hA
    rw [Finset.mem_filter] at hA
    obtain ⟨hAimg,hcard⟩ := hA
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hAimg
    apply Finset.mem_image.mpr
    refine ⟨B,?_,rfl⟩
    rw [Finset.mem_filter]
    exact ⟨hB,by simpa using hcard⟩
  · intro hA
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
    rw [Finset.mem_filter] at hB
    rw [Finset.mem_filter]
    constructor
    · exact Finset.mem_image.mpr ⟨B,hB.1,rfl⟩
    · simpa using hB.2

theorem largeBlocks_completion_image_eq_row_image {n : ℕ} {bs : List ℕ}
    (hlarge : ∀ m ∈ bs, 3 ≤ (decode n m).card) (e : Fin n ≃ Fin n) :
    Order8LowcliqueOMAAdapter.largeBlocks
      (((completeBlocks n bs).toFinset.image (decode n)).image (Finset.map e.toEmbedding)) =
      (bs.toFinset.image (decode n)).image (Finset.map e.toEmbedding) := by
  rw [largeBlocks_image_eq_image_largeBlocks]
  rw [largeBlocks_decoded_completeBlocks_eq hlarge]

theorem coverProperColoring_of_exactH4Input_completion_image_termRow
    {L : Finset (Finset (Fin 13))} (hinput : FiniteH4MasterIntegration.ExactH4Input L)
    (e : Fin 13 ≃ Fin 13) (bs : List ℕ) (w packed : ℕ)
    (hlarge : ∀ m ∈ bs, 3 ≤ (decode 13 m).card)
    (hcomp : L = ((completeBlocks 13 bs).toFinset.image (decode 13)).image
      (Finset.map e.toEmbedding))
    (hrow : termRowOK 13 w bs packed = true) :
    E19TerminalColoringBridge.CoverProperColoring L := by
  have hlargemap : Order8LowcliqueOMAAdapter.largeBlocks L =
      (bs.toFinset.image (decode 13)).image (Finset.map e.toEmbedding) := by
    rw [hcomp]
    exact largeBlocks_completion_image_eq_row_image hlarge e
  exact ExactH4CompletionReconstruction.coverProperColoring_of_exactH4Input_representative_termRow
    hinput e bs w packed hlargemap hrow



theorem hlarge_of_validBlocksBits {bs : List ℕ}
    (hvalid : E19ValidBlocksBitsReflection.validBlocksBits bs = true) :
    ∀ m ∈ bs, 3 ≤ (decode 13 m).card := by
  intro m hm
  have hV := E19ValidBlocksBitsReflection.validFam_of_validBlocksBits hvalid
  exact (hV.1 (decode 13 m) (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hm))).1

/-- Convenient endpoint form directly powered by the executable catalog-row validator. -/
theorem coverProperColoring_of_exactH4Input_completion_image_termRow_valid
    {L : Finset (Finset (Fin 13))} (hinput : FiniteH4MasterIntegration.ExactH4Input L)
    (e : Fin 13 ≃ Fin 13) (bs : List ℕ) (w packed : ℕ)
    (hvalid : E19ValidBlocksBitsReflection.validBlocksBits bs = true)
    (hcomp : L = ((completeBlocks 13 bs).toFinset.image (decode 13)).image
      (Finset.map e.toEmbedding))
    (hrow : termRowOK 13 w bs packed = true) :
    E19TerminalColoringBridge.CoverProperColoring L :=
  coverProperColoring_of_exactH4Input_completion_image_termRow
    hinput e bs w packed (hlarge_of_validBlocksBits hvalid) hcomp hrow

#print axioms pairIndicesX_spec
#print axioms card_decode_pairMask_of_mem_pairIndicesX
#print axioms card_decode_of_mem_implicitPairBlocks
#print axioms largeBlocks_decoded_completeBlocks_eq
#print axioms largeBlocks_image_eq_image_largeBlocks
#print axioms largeBlocks_completion_image_eq_row_image
#print axioms coverProperColoring_of_exactH4Input_completion_image_termRow
#print axioms hlarge_of_validBlocksBits
#print axioms coverProperColoring_of_exactH4Input_completion_image_termRow_valid

end CanonicalTerminalCompletionTransport
