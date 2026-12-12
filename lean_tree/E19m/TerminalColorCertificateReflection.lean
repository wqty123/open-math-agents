import E19m.SplitBridge
import E19m.Bridge
import E19m.TerminalColoringBridge

/-!
Reflection of packed complete-block colour certificates into the terminal-coloring
interface used by exact-H4 completion transport.

The certificate checker colours `completeBlocks`: stored large masks plus uncovered
implicit pair masks.  The terminal interface quantifies over `eligibleLike` lines.
This file proves the latter are included in the former, without assuming any ordering
or validity property of the row mask list.
-/

open Finset E19Atomic E19AtomicMask

namespace E19Split

open E19TerminalColoringBridge

theorem testBit_of_land_eq_self {a b : ℕ} (h : a &&& b = a) (v : ℕ)
    (ha : a.testBit v = true) : b.testBit v = true := by
  have hv := congrArg (fun x => x.testBit v) h
  rw [Nat.testBit_and, ha] at hv
  simpa using hv

theorem subset_decode_of_land_encode_self {n : ℕ} {A : Finset (Fin n)} {b : ℕ}
    (h : (encode A &&& b) = encode A) : A ⊆ decode n b := by
  intro x hx
  rw [decode, Finset.mem_filter]
  exact ⟨Finset.mem_univ x, testBit_of_land_eq_self h x.val ((testBit_encode A x).mpr hx)⟩

/-- If a pair line is linear against every decoded large line, no large mask covers it. -/
theorem coverCount_eq_zero_of_pair_linear {large : List Nat} {A : Finset (Fin 13)}
    (hcard : A.card = 2)
    (hlin : ∀ U ∈ large.toFinset.image (decode 13), (A ∩ U).card ≤ 1) :
    coverCount large (encode A) = 0 := by
  unfold coverCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro b hb hcov
  have hcoveq : (encode A &&& b) = encode A := by
    simpa [covers] using hcov
  have hsub : A ⊆ decode 13 b := subset_decode_of_land_encode_self hcoveq
  have hU : decode 13 b ∈ large.toFinset.image (decode 13) :=
    Finset.mem_image.mpr ⟨b, List.mem_toFinset.mpr hb, rfl⟩
  have hle := hlin _ hU
  have hinter : A ∩ decode 13 b = A := Finset.inter_eq_left.mpr hsub
  rw [hinter, hcard] at hle
  omega

theorem mem_pairIndicesX {n i j : ℕ} (hi : i < n) (hij : i < j) (hj : j < n) :
    (i,j) ∈ pairIndicesX n := by
  unfold pairIndicesX
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_range']
  refine ⟨i, hi, ?_⟩
  refine ⟨j, ?_, rfl⟩
  exact ⟨j-(i+1), by omega, by omega⟩

/-- Every uncovered linear pair occurs among the executable implicit-pair blocks. -/
theorem encode_mem_implicitPairBlocks_of_pair_linear {large : List Nat} {A : Finset (Fin 13)}
    (hcard : A.card = 2)
    (hlin : ∀ U ∈ large.toFinset.image (decode 13), (A ∩ U).card ≤ 1) :
    encode A ∈ implicitPairBlocks 13 large := by
  obtain ⟨i,j,hij,henc⟩ := (pair_mask_iff A).mp hcard
  have hp : pairMask (i.val,j.val) = encode A := by
    unfold pairMask bit
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    simp [henc]
  rw [implicitPairBlocks, List.mem_filterMap]
  refine ⟨(i.val,j.val), mem_pairIndicesX i.isLt hij j.isLt, ?_⟩
  rw [hp]
  have hz := coverCount_eq_zero_of_pair_linear hcard hlin
  simp [hz]

/-- Every terminal-eligible line is represented in the executable pair completion. -/
theorem mem_decoded_completeBlocks_of_eligibleLike {large : List Nat} {A : Finset (Fin 13)}
    (h : eligibleLike (large.toFinset.image (decode 13)) A) :
    A ∈ (completeBlocks 13 large).toFinset.image (decode 13) := by
  rcases h with hA | ⟨hcard,hlin⟩
  · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hA
    refine Finset.mem_image.mpr ⟨u,?_,rfl⟩
    rw [List.mem_toFinset, completeBlocks, List.mem_append]
    exact Or.inl (List.mem_toFinset.mp hu)
  · refine Finset.mem_image.mpr ⟨encode A,?_,decode_encode A⟩
    rw [List.mem_toFinset, completeBlocks, List.mem_append]
    exact Or.inr (encode_mem_implicitPairBlocks_of_pair_linear hcard hlin)


/-- Direct adapter for the cyclic/modular terminal rows used by the actual artifacts.
`termRowOK` already re-checks the untrusted vertex permutation internally; its semantic
`Colored` conclusion is definitionally the same quantification as
`TerminalCertificateColoring`. -/
theorem terminalCertificateColoring_of_termRowOK {large : List Nat} {w packed : Nat}
    (hrow : termRowOK 13 w large packed = true) :
    TerminalCertificateColoring (large.toFinset.image (decode 13)) := by
  exact termRow_sound (by norm_num) hrow

/-- A kernel-checked packed colouring of the executable completion is exactly a terminal
certificate coloring of the decoded large-line family. -/
theorem terminalCertificateColoring_of_colorCertificateOK {large : List Nat} {packed : Nat}
    (hrow : colorCertificateOK 13 (completeBlocks 13 large) packed = true) :
    TerminalCertificateColoring (large.toFinset.image (decode 13)) := by
  obtain ⟨c,hproper⟩ := colorCertificate_sound hrow
  refine ⟨c,?_⟩
  intro A B hA hB hne hmeet
  exact hproper A B
    (mem_decoded_completeBlocks_of_eligibleLike hA)
    (mem_decoded_completeBlocks_of_eligibleLike hB) hne hmeet

#print axioms coverCount_eq_zero_of_pair_linear
#print axioms encode_mem_implicitPairBlocks_of_pair_linear
#print axioms mem_decoded_completeBlocks_of_eligibleLike
#print axioms terminalCertificateColoring_of_termRowOK
#print axioms terminalCertificateColoring_of_colorCertificateOK

end E19Split
