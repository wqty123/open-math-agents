import E19m.PureTripleDegreeScan
import E19m.QuickScanMaskReflection
import E19m.ValidBiglineCostReflection
import Mathlib.Tactic

open Finset E19Atomic E19AtomicMask E19Sat
open E19WeightedDegreeDeletion SizeInterMaximality

namespace E19VertexDegreeMaskReflection

/-- Executable vertex-degree count from encoded parent-row masks. -/
def degBits (bs : List ℕ) (v : ℕ) : ℕ :=
  (bs.map fun m => if m.testBit v then 1 else 0).sum

/-- Executable vertex-degree sum of an encoded candidate line.  The finite sum over
`Finset.univ` is still kernel-evaluable because `Fin 13` is a small enumerable type. -/
def sigBits (bs : List ℕ) (b : ℕ) : ℕ :=
  Finset.univ.sum fun v : Fin 13 => if b.testBit v.val then degBits bs v.val else 0

theorem degBits_eq_deg {bs : List ℕ} (hwf : wfBlocks bs = true) (v : Fin 13) :
    degBits bs v.val = deg (bs.toFinset.image (decode 13)) v := by
  classical
  have hw := hwf
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hb, hnd⟩ := hw
  unfold degBits deg
  rw [Finset.card_filter]
  trans (∑ m ∈ bs.toFinset, (if m.testBit v.val = true then 1 else 0))
  · exact (List.sum_toFinset (fun m => if m.testBit v.val = true then 1 else 0) hnd).symm
  · rw [Finset.sum_image (dec_inj hb)]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hv : v ∈ decode 13 m <;> simp [decode] at hv ⊢

#print axioms degBits_eq_deg

theorem sigBits_eq_sig {bs : List ℕ} (hwf : wfBlocks bs = true) (x : Finset (Fin 13)) :
    sigBits bs (encode x) = sig (bs.toFinset.image (decode 13)) x := by
  classical
  unfold sigBits sig
  simp only [degBits_eq_deg hwf]
  have htest : ∀ v : Fin 13, ((encode x).testBit v.val = true) ↔ v ∈ x := by
    intro v
    exact testBit_encode x v
  have hfilter : Finset.univ.filter (fun v : Fin 13 => v ∈ x) = x := by
    ext v
    simp
  rw [← hfilter]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hxv : v ∈ x <;> simp [htest v, hxv]

#print axioms sigBits_eq_sig

/-- Degree-based executable tied-pass test.  It uses only the 13 vertex-degree counters
(`degBits`) and row/candidate incidence bits; no line×line intersection counters. -/
def degTiedPassBits (bs : List ℕ) (b : ℕ) : Bool :=
  bs.all fun m =>
    if popc m = popc b then
      decide (sigBits bs m - popc b + (if E19QuickScanMaskReflection.interBits m b then 1 else 0) ≤ sigBits bs b)
    else true

/-- Exact reflection of the degree-based executable tied-pass test for legal fresh
candidates in a linear parent. -/
theorem degTiedPassBits_iff_tiedPass {bs : List ℕ}
    (hwf : wfBlocks bs = true) {x : Finset (Fin 13)}
    (hx : x ∉ bs.toFinset.image (decode 13))
    (hlin : ∀ a ∈ bs.toFinset.image (decode 13), ∀ b ∈ bs.toFinset.image (decode 13),
      a ≠ b → (a ∩ b).card ≤ 1)
    (hpair : ∀ m ∈ bs.toFinset.image (decode 13), (m ∩ x).card ≤ 1) :
    degTiedPassBits bs (encode x) = true ↔
      TiedPass (bs.toFinset.image (decode 13)) x := by
  classical
  let F := bs.toFinset.image (decode 13)
  have hbnd : ∀ m ∈ bs, m < 8192 := by
    have hw := hwf
    simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
    exact hw.1
  have hsem := E19PureTripleDegreeScan.tiedPass_iff_degree_sum_constCard_of_linear
    F x hx hlin hpair
  rw [hsem]
  unfold degTiedPassBits
  rw [List.all_eq_true]
  constructor
  · intro h m hm htie
    rw [Finset.mem_image] at hm
    rcases hm with ⟨u, hu, rfl⟩
    have huList := List.mem_toFinset.mp hu
    have hu13 : u < 8192 := hbnd u huList
    have hrow := h u huList
    have hpop : popc u = popc (encode x) := by
      rw [← card_decode u, ← card_decode (encode x), decode_encode x]
      exact htie
    rw [hpop, if_pos rfl, decide_eq_true_eq] at hrow
    have hencu : encode (decode 13 u) = u := encode_decode (by simpa using hu13)
    have hsu0 := sigBits_eq_sig hwf (decode 13 u)
    rw [hencu] at hsu0
    have hsx := sigBits_eq_sig hwf x
    have hib := E19QuickScanMaskReflection.interBits_eq_decide_intersects hu13 (encode_lt x)
    rw [hsu0, hsx] at hrow
    have hpopx : popc (encode x) = x.card := by
      rw [← card_decode, decode_encode]
    rw [hpopx] at hrow
    by_cases hi : Intersects (decode 13 u) x
    · have ht : E19QuickScanMaskReflection.interBits u (encode x) = true := by
        rw [hib]
        simp [hi, decode_encode]
      simp [ht] at hrow
      simp [hi]
      omega
    · have ht : E19QuickScanMaskReflection.interBits u (encode x) = false := by
        rw [hib]
        simp [hi, decode_encode]
      simp [ht] at hrow
      simp [hi]
      omega
  · intro h u hu
    by_cases hs : popc u = popc (encode x)
    · rw [if_pos hs, decide_eq_true_eq]
      have hu13 : u < 8192 := hbnd u hu
      have hm : decode 13 u ∈ bs.toFinset.image (decode 13) :=
        Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hu)
      have hcard : (decode 13 u).card = x.card := by
        rw [card_decode]
        have hpopx : popc (encode x) = x.card := by
          rw [← card_decode, decode_encode]
        rw [← hpopx]
        exact hs
      have hh := h _ hm hcard
      have hencu : encode (decode 13 u) = u := encode_decode (by simpa using hu13)
      have hsu0 := sigBits_eq_sig hwf (decode 13 u)
      rw [hencu] at hsu0
      have hsx := sigBits_eq_sig hwf x
      have hib := E19QuickScanMaskReflection.interBits_eq_decide_intersects hu13 (encode_lt x)
      rw [hsu0, hsx]
      have hpopx : popc (encode x) = x.card := by
        rw [← card_decode, decode_encode]
      rw [hpopx]
      by_cases hi : Intersects (decode 13 u) x
      · have ht : E19QuickScanMaskReflection.interBits u (encode x) = true := by
          rw [hib]
          simp [hi, decode_encode]
        have hh' := hh
        simp [hi] at hh'
        simp [ht]
        omega
      · have ht : E19QuickScanMaskReflection.interBits u (encode x) = false := by
          rw [hib]
          simp [hi, decode_encode]
        have hh' := hh
        simp [hi] at hh'
        simp [ht]
        omega
    · rw [if_neg hs]

#print axioms degTiedPassBits_iff_tiedPass

/-- Complete degree-counter scan: legality, size dominance, and tied pass.  Unlike
`quickScanMask`, its arithmetic uses only vertex-degree counters and row incidence bits. -/
def quickScanDegMask (bs : List ℕ) (b : ℕ) : Bool :=
  legalBits bs b && E19QuickScanMaskReflection.sizeDominatesBits bs b && degTiedPassBits bs b

/-- Exact reflection of the complete degree-counter scan for a valid linear parent. -/
theorem quickScanDegMask_iff_scanInsertionOK {bs : List ℕ}
    (hwf : wfBlocks bs = true)
    (hvalid : ValidFam (bs.toFinset.image (decode 13))) (x : Finset (Fin 13)) :
    quickScanDegMask bs (encode x) = true ↔
      E19SIScanInsertionBridge.SIScanInsertionOK
        (bs.toFinset.image (decode 13)) x := by
  unfold quickScanDegMask E19SIScanInsertionBridge.SIScanInsertionOK
  rw [Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hlegal, hsize⟩, htie⟩
    have hlegsem := (E19LegalBitsReflect.legalBits_iff_legal hwf (encode_lt x)).mp hlegal
    have hxnot := E19SIScanInsertionBridge.not_mem_of_legal hlegsem
    rw [decode_encode] at hlegsem hxnot
    have hpair : ∀ m ∈ bs.toFinset.image (decode 13), (m ∩ x).card ≤ 1 := by
      intro m hm
      have hh := hlegsem.2.2.1 m hm
      rwa [Finset.inter_comm] at hh
    have ht0 := (degTiedPassBits_iff_tiedPass hwf hxnot hvalid.2.1 hpair).mp htie
    refine ⟨hxnot, hlegsem, ?_, ht0⟩
    have hs := (E19QuickScanMaskReflection.sizeDominatesBits_iff (bs := bs) (b := encode x)).mp hsize
    rwa [decode_encode] at hs
  · rintro ⟨hxnot, hlegal, hsize, htie⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hlegal' : Legal (bs.toFinset.image (decode 13)) (decode 13 (encode x)) := by
        rwa [decode_encode]
      exact (E19LegalBitsReflect.legalBits_iff_legal hwf (encode_lt x)).mpr hlegal'
    · apply (E19QuickScanMaskReflection.sizeDominatesBits_iff (bs := bs) (b := encode x)).mpr
      rwa [decode_encode]
    · have hpair : ∀ m ∈ bs.toFinset.image (decode 13), (m ∩ x).card ≤ 1 := by
        intro m hm
        have hh := hlegal.2.2.1 m hm
        rwa [Finset.inter_comm] at hh
      exact (degTiedPassBits_iff_tiedPass hwf hxnot hvalid.2.1 hpair).mpr htie

#print axioms quickScanDegMask_iff_scanInsertionOK

/-- Pair/cost-valued adapter with the same shape as the certificate checker's generic
`quickScan` parameter. -/
def quickScanDegPair (bs : List ℕ) (bc : ℕ × ℕ) : Bool :=
  decide (bc.2 = costof (popc bc.1)) && quickScanDegMask bs bc.1

theorem quickScanDegPair_true_of_scanInsertionOK {bs : List ℕ}
    (hwf : wfBlocks bs = true)
    (hvalid : ValidFam (bs.toFinset.image (decode 13))) {x : Finset (Fin 13)}
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK
      (bs.toFinset.image (decode 13)) x) :
    quickScanDegPair bs (encode x, costof (popc (encode x))) = true := by
  unfold quickScanDegPair
  simp [quickScanDegMask_iff_scanInsertionOK hwf hvalid x, hscan]

#print axioms quickScanDegPair_true_of_scanInsertionOK

/-- Dense-H4 cost-convention version of the pair adapter completeness theorem. -/
theorem quickScanDegPair_true_of_scanInsertionOK_validBiglineCost {bs : List ℕ}
    (hwf : wfBlocks bs = true)
    (hvalid : E19ValidBiglineCostReflection.ValidBiglineCost (bs.toFinset.image (decode 13)))
    {x : Finset (Fin 13)}
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK
      (bs.toFinset.image (decode 13)) x) :
    quickScanDegPair bs (encode x, costof (popc (encode x))) = true := by
  have hv := (E19ValidBiglineCostReflection.validBiglineCost_iff_validFam _).mp hvalid
  exact quickScanDegPair_true_of_scanInsertionOK hwf hv hscan

#print axioms quickScanDegPair_true_of_scanInsertionOK_validBiglineCost


theorem all_zip_self_prodmap (P : ℕ → ℕ → Bool) (f : ℕ → ℕ) (bs : List ℕ) :
    ((bs.zip bs).all fun p => P p.1 (f p.2)) = bs.all fun m => P m (f m) := by
  induction bs with
  | nil => rfl
  | cons m ms ih => simp [ih]

/-- Hoisted version of the degree scan: parent-row degree sums are computed once per
node rather than once per candidate.  This is the form that should be benchmarked in
kernel artifacts; the unhoisted version above is the semantic convenience form. -/
def degTiedPassBitsHoisted (bs rowSigs : List ℕ) (candSig b : ℕ) : Bool :=
  (bs.zip rowSigs).all fun mr =>
    if popc mr.1 = popc b then
      decide (mr.2 - popc b + (if E19QuickScanMaskReflection.interBits mr.1 b then 1 else 0) ≤ candSig)
    else true

theorem degTiedPassBitsHoisted_eq (bs : List ℕ) (b : ℕ) :
    degTiedPassBitsHoisted bs (bs.map (sigBits bs)) (sigBits bs b) b =
      degTiedPassBits bs b := by
  unfold degTiedPassBitsHoisted degTiedPassBits
  rw [List.zip_map_right]
  rw [List.all_map]
  exact all_zip_self_prodmap
    (fun m r =>
      if popc m = popc b then
        decide (r - popc b + (if E19QuickScanMaskReflection.interBits m b then 1 else 0) ≤ sigBits bs b)
      else true)
    (sigBits bs) bs

/-- Complete hoisted degree scan. -/
def quickScanDegMaskHoisted (bs rowSigs : List ℕ) (b : ℕ) : Bool :=
  legalBits bs b && E19QuickScanMaskReflection.sizeDominatesBits bs b &&
    degTiedPassBitsHoisted bs rowSigs (sigBits bs b) b

theorem quickScanDegMaskHoisted_eq (bs : List ℕ) (b : ℕ) :
    quickScanDegMaskHoisted bs (bs.map (sigBits bs)) b = quickScanDegMask bs b := by
  unfold quickScanDegMaskHoisted quickScanDegMask
  rw [degTiedPassBitsHoisted_eq]

/-- Pair adapter for the hoisted scan. -/
def quickScanDegPairHoisted (bs rowSigs : List ℕ) (bc : ℕ × ℕ) : Bool :=
  decide (bc.2 = costof (popc bc.1)) && quickScanDegMaskHoisted bs rowSigs bc.1

theorem quickScanDegPairHoisted_eq (bs : List ℕ) (bc : ℕ × ℕ) :
    quickScanDegPairHoisted bs (bs.map (sigBits bs)) bc = quickScanDegPair bs bc := by
  unfold quickScanDegPairHoisted quickScanDegPair
  rw [quickScanDegMaskHoisted_eq]

#print axioms degTiedPassBitsHoisted_eq
#print axioms quickScanDegPairHoisted_eq

end E19VertexDegreeMaskReflection
