import E19m.ScanOrderEnumeration
import E19m.ScanPassEnumeration

/-!
Scan-pass candidates in the exact stream order.

`ScanPassEnumeration` proves correctness of the numeric finite candidate universe.  This
module reuses the semantic scan reflection but keeps the tuple-lexicographic order used by
the compact fixed-order witness stream.
-/

namespace E19ScanOrderPassEnumeration

open Finset E19Atomic E19AtomicMask E19Sat
open E19ScanOrderEnumeration E19WeightedDegreeDeletion

set_option maxRecDepth 1000000 in
theorem scanStreamCandidateMasks_bound :
    ∀ m ∈ scanStreamCandidateMasks, m < 8192 := by
  decide +kernel

theorem encode_mem_scanStreamCandidateMasks_of_scanInsertionOK {bs : List ℕ}
    (x : Finset (Fin 13))
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK
      (bs.toFinset.image (decode 13)) x) :
    encode x ∈ scanStreamCandidateMasks := by
  have h3 := hscan.2.1.1
  have h5 := hscan.2.1.2.1
  rw [scanStreamCandidateMasks, List.mem_flatMap]
  rcases lt_or_ge x.card 4 with hlt | hge4
  · have hs : x.card = 3 := by omega
    exact ⟨3, by decide, mem_scanOrderMasks_of_card (sz:=3) x (by omega)⟩
  · rcases lt_or_ge x.card 5 with hlt5 | hge5
    · have hs : x.card = 4 := by omega
      exact ⟨4, by decide, mem_scanOrderMasks_of_card (sz:=4) x (by omega)⟩
    · have hs : x.card = 5 := by omega
      exact ⟨5, by decide, mem_scanOrderMasks_of_card (sz:=5) x (by omega)⟩

/-- Scan-pass masks in the compact stream's tuple-lexicographic candidate order. -/
def passingStreamCandidateMasks (bs : List ℕ) : List ℕ :=
  scanStreamCandidateMasks.filter fun b =>
    E19VertexDegreeMaskReflection.quickScanDegMask bs b

/-- Semantic finite set view of the stream-ordered scan-pass list. -/
def passingStreamCandidates (bs : List ℕ) : Finset (Finset (Fin 13)) :=
  (passingStreamCandidateMasks bs).toFinset.image (decode 13)

theorem mem_passingStreamCandidates_iff_scanInsertionOK {bs : List ℕ}
    (hwf : wfBlocks bs = true)
    (hvalid : ValidFam (bs.toFinset.image (decode 13))) (x : Finset (Fin 13)) :
    x ∈ passingStreamCandidates bs ↔
      E19SIScanInsertionBridge.SIScanInsertionOK
        (bs.toFinset.image (decode 13)) x := by
  unfold passingStreamCandidates
  constructor
  · intro hx
    obtain ⟨m, hm, hmx⟩ := Finset.mem_image.mp hx
    have hmList : m ∈ passingStreamCandidateMasks bs := List.mem_toFinset.mp hm
    unfold passingStreamCandidateMasks at hmList
    rw [List.mem_filter] at hmList
    obtain ⟨hmuniv, hpassbit⟩ := hmList
    subst hmx
    have hm13 : m < 8192 := scanStreamCandidateMasks_bound m hmuniv
    have henc : encode (decode 13 m) = m := encode_decode hm13
    rw [← henc] at hpassbit
    exact (E19VertexDegreeMaskReflection.quickScanDegMask_iff_scanInsertionOK
      hwf hvalid (decode 13 m)).mp hpassbit
  · intro hscan
    apply Finset.mem_image.mpr
    refine ⟨encode x, ?_, decode_encode x⟩
    apply List.mem_toFinset.mpr
    unfold passingStreamCandidateMasks
    rw [List.mem_filter]
    constructor
    · exact encode_mem_scanStreamCandidateMasks_of_scanInsertionOK x hscan
    · exact (E19VertexDegreeMaskReflection.quickScanDegMask_iff_scanInsertionOK
        hwf hvalid x).mpr hscan

#print axioms scanStreamCandidateMasks_bound
#print axioms encode_mem_scanStreamCandidateMasks_of_scanInsertionOK
#print axioms mem_passingStreamCandidates_iff_scanInsertionOK

end E19ScanOrderPassEnumeration
