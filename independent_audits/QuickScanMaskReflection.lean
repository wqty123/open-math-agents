import E19m.E19LegalBitsReflect
import E19m.SIScanInsertionBridge
import Mathlib.Tactic

open Finset E19Atomic E19AtomicMask E19Sat
open SizeInterMaximality

namespace E19QuickScanMaskReflection

/-- Mask-level intersection test. -/
def interBits (u b : ℕ) : Bool := (u &&& b) != 0

theorem interBits_eq_decide_intersects {u b : ℕ}
    (hu : u < 8192) (hb : b < 8192) :
    interBits u b = decide (Intersects (decode 13 u) (decode 13 b)) := by
  apply Bool.eq_iff_iff.mpr
  rw [interBits, bne_iff_ne, decide_eq_true_eq]
  have henc : encode (decode 13 u ∩ decode 13 b) = u &&& b := by
    rw [encode_inter, encode_decode (by simpa using hu), encode_decode (by simpa using hb)]
  have hcard : (decode 13 u ∩ decode 13 b).card = count (u &&& b) := by
    rw [← count_encode (decode 13 u ∩ decode 13 b), henc]
  constructor
  · intro hne
    have hcne : count (u &&& b) ≠ 0 := by
      intro hc
      exact hne ((count_zero_iff _).mp hc)
    have hpos : 0 < (decode 13 u ∩ decode 13 b).card := by
      rw [hcard]
      omega
    exact Finset.card_pos.mp hpos
  · intro hi hz
    have hpos : 0 < (decode 13 u ∩ decode 13 b).card := Finset.card_pos.mpr hi
    rw [hcard, hz] at hpos
    have hc0 : count 0 = 0 := by simp [count]
    omega

/-- Executable intersection count of one encoded line against the encoded parent rows. -/
def interCountBits (bs : List ℕ) (b : ℕ) : ℕ :=
  (bs.map fun u => if u != b && interBits u b then 1 else 0).sum

theorem interCountBits_eq_interCount {bs : List ℕ} {b : ℕ}
    (hw : wfBlocks bs = true) (hb : b < 8192) :
    interCountBits bs b =
      interCount (bs.toFinset.image (decode 13)) (decode 13 b) := by
  have hwf0 := hw
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hbnd, hnd⟩ := hw
  unfold interCountBits interCount
  rw [Finset.sum_image (dec_inj hbnd)]
  rw [List.sum_toFinset _ hnd]
  apply congrArg List.sum
  rw [List.map_eq_map_iff]
  intro u hu
  have huList := hu
  have hu13 : u < 8192 := hbnd u huList
  have hEqBool : (u != b) = decide (decode 13 u ≠ decode 13 b) := by
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne, decide_eq_true_eq]
    constructor
    · intro hub hdeq
      have henc : encode (decode 13 u) = encode (decode 13 b) := by rw [hdeq]
      rw [encode_decode (by simpa using hu13), encode_decode (by simpa using hb)] at henc
      exact hub henc
    · intro hdeq hub
      subst hub
      exact hdeq rfl
  have hIntBool := interBits_eq_decide_intersects hu13 hb
  rw [hEqBool, hIntBool]
  by_cases hne : decode 13 u ≠ decode 13 b <;> by_cases hi : Intersects (decode 13 u) (decode 13 b) <;> simp [hne, hi]

/-- Executable size-dominance check. -/
def sizeDominatesBits (bs : List ℕ) (b : ℕ) : Bool :=
  bs.all fun u => decide (popc u ≤ popc b)

theorem sizeDominatesBits_iff {bs : List ℕ} {b : ℕ} :
    sizeDominatesBits bs b = true ↔
      SizeDominates (bs.toFinset.image (decode 13)) (decode 13 b) := by
  unfold sizeDominatesBits SizeDominates
  rw [List.all_eq_true]
  constructor
  · intro h m hm
    rw [Finset.mem_image] at hm
    rcases hm with ⟨u, hu, rfl⟩
    have hb := h u (List.mem_toFinset.mp hu)
    rw [decide_eq_true_eq] at hb
    rwa [card_decode, card_decode]
  · intro h u hu
    rw [decide_eq_true_eq]
    have hm : decode 13 u ∈ bs.toFinset.image (decode 13) :=
      Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu)
    have hh := h _ hm
    rwa [card_decode, card_decode] at hh

/-- Executable tied-pass check.  Only same-size rows constrain the candidate;
smaller rows never tie lexicographically even when their intersection count is high. -/
def tiedPassBits (bs : List ℕ) (b : ℕ) : Bool :=
  bs.all fun u =>
    if popc u = popc b then
      decide (interCountBits bs u + (if interBits u b then 1 else 0) ≤ interCountBits bs b)
    else true

theorem tiedPassBits_iff {bs : List ℕ} {b : ℕ}
    (hw : wfBlocks bs = true) (hb : b < 8192) :
    tiedPassBits bs b = true ↔
      TiedPass (bs.toFinset.image (decode 13)) (decode 13 b) := by
  have hwf0 := hw
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hbnd, hnd⟩ := hw
  unfold tiedPassBits TiedPass
  rw [List.all_eq_true]
  constructor
  · intro h m hm hcard
    rw [Finset.mem_image] at hm
    rcases hm with ⟨u, hu, rfl⟩
    have huList := List.mem_toFinset.mp hu
    have hu13 : u < 8192 := hbnd u huList
    have hrow := h u huList
    have hpop : popc u = popc b := by simpa [card_decode] using hcard
    rw [hpop, if_pos rfl, decide_eq_true_eq] at hrow
    have hcu : interCountBits bs u = interCount (bs.toFinset.image (decode 13)) (decode 13 u) :=
      interCountBits_eq_interCount hwf0 hu13
    have hcb : interCountBits bs b = interCount (bs.toFinset.image (decode 13)) (decode 13 b) :=
      interCountBits_eq_interCount hwf0 hb
    have hib := interBits_eq_decide_intersects hu13 hb
    rw [hcu, hcb] at hrow
    by_cases hi : Intersects (decode 13 u) (decode 13 b)
    · have ht : interBits u b = true := by rw [hib]; simp [hi]
      simp [ht] at hrow
      simp [hi]
      omega
    · have ht : interBits u b = false := by
        rw [hib]
        simp [hi]
      simp [ht] at hrow
      simp [hi]
      omega
  · intro h u hu
    by_cases hs : popc u = popc b
    · rw [if_pos hs, decide_eq_true_eq]
      have hu13 : u < 8192 := hbnd u hu
      have hm : decode 13 u ∈ bs.toFinset.image (decode 13) :=
        Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu)
      have hcard : (decode 13 u).card = (decode 13 b).card := by
        simpa [card_decode] using hs
      have hh := h _ hm hcard
      have hcu : interCountBits bs u = interCount (bs.toFinset.image (decode 13)) (decode 13 u) :=
        interCountBits_eq_interCount hwf0 hu13
      have hcb : interCountBits bs b = interCount (bs.toFinset.image (decode 13)) (decode 13 b) :=
        interCountBits_eq_interCount hwf0 hb
      have hib := interBits_eq_decide_intersects hu13 hb
      rw [hcu, hcb]
      by_cases hi : Intersects (decode 13 u) (decode 13 b)
      · have ht : interBits u b = true := by rw [hib]; simp [hi]
        have hh' := hh
        simp [hi] at hh'
        simp [ht]
        omega
      · have ht : interBits u b = false := by rw [hib]; simp [hi]
        have hh' := hh
        simp [hi] at hh'
        simp [ht]
        omega
    · rw [if_neg hs]

/-- Complete executable mask scan: legality, size dominance, and tied pass. -/
def quickScanMask (bs : List ℕ) (b : ℕ) : Bool :=
  legalBits bs b && sizeDominatesBits bs b && tiedPassBits bs b

/-- Exact reflection of the executable mask scan onto `SIScanInsertionOK`. -/
theorem quickScanMask_iff_scanInsertionOK {bs : List ℕ}
    (hw : wfBlocks bs = true) (x : Finset (Fin 13)) :
    quickScanMask bs (encode x) = true ↔
      E19SIScanInsertionBridge.SIScanInsertionOK
        (bs.toFinset.image (decode 13)) x := by
  unfold quickScanMask E19SIScanInsertionBridge.SIScanInsertionOK
  rw [Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hlegal, hsize⟩, htie⟩
    have hlegsem := (E19LegalBitsReflect.legalBits_iff_legal hw (encode_lt x)).mp hlegal
    have hxnot := E19SIScanInsertionBridge.not_mem_of_legal hlegsem
    rw [decode_encode] at hlegsem hxnot
    refine ⟨hxnot, hlegsem, ?_, ?_⟩
    · have hs := (sizeDominatesBits_iff (bs := bs) (b := encode x)).mp hsize
      rwa [decode_encode] at hs
    · have ht := (tiedPassBits_iff hw (encode_lt x)).mp htie
      rwa [decode_encode] at ht
  · rintro ⟨hxnot, hlegal, hsize, htie⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hlegal' : Legal (bs.toFinset.image (decode 13)) (decode 13 (encode x)) := by
        rwa [decode_encode]
      exact (E19LegalBitsReflect.legalBits_iff_legal hw (encode_lt x)).mpr hlegal'
    · apply (sizeDominatesBits_iff (bs := bs) (b := encode x)).mpr
      rwa [decode_encode]
    · apply (tiedPassBits_iff hw (encode_lt x)).mpr
      rwa [decode_encode]

#print axioms interCountBits_eq_interCount
#print axioms tiedPassBits_iff
#print axioms quickScanMask_iff_scanInsertionOK

end E19QuickScanMaskReflection
