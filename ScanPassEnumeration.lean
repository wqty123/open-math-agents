import E19m.VertexDegreeMaskReflection

open Finset E19Atomic E19AtomicMask E19Sat
open E19WeightedDegreeDeletion SizeInterMaximality

namespace E19ScanPassEnumeration

/-- Scan candidate row sizes. -/
abbrev scanSize (k : ℕ) : Prop := k = 3 ∨ k = 4 ∨ k = 5

/-- Boolean scan-size test. -/
def scanSizeB (k : ℕ) : Bool := decide (k = 3) || decide (k = 4) || decide (k = 5)

theorem scanSizeB_eq_decide (k : ℕ) : scanSizeB k = decide (scanSize k) := by
  unfold scanSizeB scanSize
  by_cases h3 : k = 3 <;> by_cases h4 : k = 4 <;> by_cases h5 : k = 5 <;> simp [h3,h4,h5]

/-- All 13-bit row masks of scan sizes 3, 4, or 5.  This is the finite candidate universe
for one scan step. -/
def scanCandidateMasks : List ℕ :=
  (List.range 8192).filter fun m => scanSizeB (popc m)

theorem mem_scanCandidateMasks {m : ℕ} :
    m ∈ scanCandidateMasks ↔ m < 8192 ∧ scanSize (popc m) := by
  simp [scanCandidateMasks, scanSizeB_eq_decide]

theorem encode_mem_scanCandidateMasks_of_scanInsertionOK {bs : List ℕ}
    (x : Finset (Fin 13))
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK
      (bs.toFinset.image (decode 13)) x) :
    encode x ∈ scanCandidateMasks := by
  rw [mem_scanCandidateMasks]
  constructor
  · exact encode_lt x
  · have hpop : popc (encode x) = x.card := by rw [← card_decode, decode_encode]
    rw [hpop]
    have h3 := hscan.2.1.1
    have h5 := hscan.2.1.2.1
    rcases lt_or_ge x.card 4 with hlt | hge4
    · left; omega
    · rcases lt_or_ge x.card 5 with hlt5 | hge5
      · right; left; omega
      · right; right; omega

/-- Executable finite scan-pass mask list for one encoded parent-row list. -/
def passingCandidateMasks (bs : List ℕ) : List ℕ :=
  scanCandidateMasks.filter fun b => E19VertexDegreeMaskReflection.quickScanDegMask bs b

/-- Semantic finite set of scan-pass candidates for one encoded parent-row list. -/
def passingCandidates (bs : List ℕ) : Finset (Finset (Fin 13)) :=
  (passingCandidateMasks bs).toFinset.image (decode 13)

theorem mem_passingCandidates_iff_scanInsertionOK {bs : List ℕ}
    (hwf : wfBlocks bs = true)
    (hvalid : ValidFam (bs.toFinset.image (decode 13))) (x : Finset (Fin 13)) :
    x ∈ passingCandidates bs ↔
      E19SIScanInsertionBridge.SIScanInsertionOK
        (bs.toFinset.image (decode 13)) x := by
  unfold passingCandidates
  constructor
  · intro hx
    obtain ⟨m, hm, hmx⟩ := Finset.mem_image.mp hx
    have hmList : m ∈ passingCandidateMasks bs := List.mem_toFinset.mp hm
    unfold passingCandidateMasks at hmList
    rw [List.mem_filter] at hmList
    obtain ⟨hmuniv, hpassbit⟩ := hmList
    have hm13 : m < 8192 := (mem_scanCandidateMasks.mp hmuniv).1
    subst hmx
    have henc : encode (decode 13 m) = m := encode_decode hm13
    rw [← henc] at hpassbit
    exact (E19VertexDegreeMaskReflection.quickScanDegMask_iff_scanInsertionOK
      hwf hvalid (decode 13 m)).mp hpassbit
  · intro hscan
    apply Finset.mem_image.mpr
    refine ⟨encode x, ?_, decode_encode x⟩
    apply List.mem_toFinset.mpr
    unfold passingCandidateMasks
    rw [List.mem_filter]
    constructor
    · exact encode_mem_scanCandidateMasks_of_scanInsertionOK x hscan
    · exact (E19VertexDegreeMaskReflection.quickScanDegMask_iff_scanInsertionOK
        hwf hvalid x).mpr hscan

#print axioms mem_passingCandidates_iff_scanInsertionOK

#print axioms scanSizeB_eq_decide
#print axioms mem_scanCandidateMasks
#print axioms encode_mem_scanCandidateMasks_of_scanInsertionOK

end E19ScanPassEnumeration
