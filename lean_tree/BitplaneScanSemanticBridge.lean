import BitplaneScanLogic
import BitplaneLaneGeometry
import SizeInterListModel

namespace BitplaneScanSemanticBridge

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic BitplaneLaneGeometry
open SizeInterMaximality SizeInterListModel

/-- Lane-level semantic soundness of the reflected size/intersection scan.

`lineVertexPlanes` is the bitplane input for the parent lines; the semantic parent list at
this lane is obtained by `laneLine`.  The argmax/hit interpretation and maximum witnesses
are exactly the once-per-batch facts validated separately by the certificate. -/
theorem tiedPass_of_scanPassPlane_lane
    {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (ams : List Nat) (mb : Vec4)
    (x : Finset (Fin 13))
    (hxnot : x ∉ lineVertexPlanes.map fun lv => laneLine lv lane)
    (hlen : (lineVertexPlanes.map fun lv => laneLine lv lane).length ≤ 15)
    (hmax : ∀ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card →
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) ≤ val4 mb lane)
    (hexists : ∃ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card ∧
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) = val4 mb lane)
    (hhit : hitMaxVal (icPlanes' lineVertexPlanes (vertValList x)) ams lane = true ↔
      ∃ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
        ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card ∧
          interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
            ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) = val4 mb lane ∧
          Intersects ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) x)
    (hpass : laneBit (scanPassPlane (fullMask width)
        (icPlanes' lineVertexPlanes (vertValList x)) ams mb) lane = true) :
    IndexedTiedPass (lineVertexPlanes.map fun lv => laneLine lv lane) x := by
  let lines : List (Finset (Fin 13)) := lineVertexPlanes.map fun lv => laneLine lv lane
  let cand : List Nat := vertValList x
  let ics : List Nat := icPlanes' lineVertexPlanes cand
  have hcount0 : countVal ics lane = countBoolVal (icVals lineVertexPlanes cand lane) :=
    countVal_icPlanes_eq lineVertexPlanes cand lane
  have hcount1 : countBoolVal (icVals lineVertexPlanes cand lane) =
      intersectsCountList lines x :=
    countBoolVal_icVals_eq_intersectsCount lineVertexPlanes lane x
  have hcount2 : intersectsCountList lines x = interCountList lines x :=
    intersectsCount_eq_interCountList_of_notMem lines x hxnot
  have hcount : countVal ics lane = interCountList lines x := by
    rw [hcount0, hcount1, hcount2]
  have hlics : ics.length ≤ 15 := by
    unfold ics icPlanes'
    simpa [lines] using hlen
  have hform := scanPassPlane_correct hl ics ams mb hlics
  rw [hpass] at hform
  have hor : countVal ics lane > val4 mb lane ∨
      (countVal ics lane = val4 mb lane ∧ hitMaxVal ics ams lane = false) :=
    of_decide_eq_true hform.symm
  have hright :
      interCountList lines x ≥ val4 mb lane ∧
        (interCountList lines x ≠ val4 mb lane ∨
          ¬ ∃ i : Fin lines.length,
            lines[i].card = x.card ∧ interCountList lines lines[i] = val4 mb lane ∧
              Intersects lines[i] x) := by
    rw [← hcount]
    rcases hor with hgt | ⟨heq, hnohit⟩
    · constructor
      · omega
      · left
        omega
    · constructor
      · omega
      · right
        intro hex
        rcases hex with ⟨i, hti, hbase, hinter⟩
        have hittrue : hitMaxVal ics ams lane = true := by
          apply hhit.mpr
          exact ⟨i, hti, hbase, hinter⟩
        rw [hittrue] at hnohit
        contradiction
  have hm := (indexedTiedPass_iff_single_maximum lines x (val4 mb lane) hmax hexists).mpr hright
  exact hm

/-- Stronger aligned version: hit interpretation is derived from per-line argmax-plane
correctness rather than assumed as a zip-level fact. -/
theorem tiedPass_of_scanPassPlane_lane_aligned
    {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (amOf : List Nat → Nat) (mb : Vec4)
    (x : Finset (Fin 13))
    (hxnot : x ∉ lineVertexPlanes.map fun lv => laneLine lv lane)
    (hlen : (lineVertexPlanes.map fun lv => laneLine lv lane).length ≤ 15)
    (hmax : ∀ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card →
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) ≤ val4 mb lane)
    (hexists : ∃ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card ∧
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) = val4 mb lane)
    (ham : ∀ lv ∈ lineVertexPlanes,
      (laneBit (amOf lv) lane = true) ↔
        (laneLine lv lane).card = x.card ∧
          interCountList (lineVertexPlanes.map fun lv2 => laneLine lv2 lane)
            (laneLine lv lane) = val4 mb lane)
    (hpass : laneBit (scanPassPlane (fullMask width)
        (icPlanes' lineVertexPlanes (vertValList x))
        (lineVertexPlanes.map amOf) mb) lane = true) :
    IndexedTiedPass (lineVertexPlanes.map fun lv => laneLine lv lane) x := by
  let lines : List (Finset (Fin 13)) := lineVertexPlanes.map fun lv => laneLine lv lane
  have hhit0 := hitMaxVal_aligned_iff_exists lineVertexPlanes lane x amOf
    (fun lv => (laneLine lv lane).card = x.card ∧
      interCountList lines (laneLine lv lane) = val4 mb lane) ham
  have hhit_mem :
      hitMaxVal (icPlanes' lineVertexPlanes (vertValList x))
          (lineVertexPlanes.map amOf) lane = true ↔
        ∃ lv ∈ lineVertexPlanes,
          (Intersects (laneLine lv lane) x ∧
            ((laneLine lv lane).card = x.card ∧
              interCountList lines (laneLine lv lane) = val4 mb lane)) := by
    exact hhit0
  have hhit_fin := (exists_laneLine_mem_iff_fin lineVertexPlanes lane
    (fun line => Intersects line x ∧
      (line.card = x.card ∧ interCountList lines line = val4 mb lane)))
  have hhit :
      hitMaxVal (icPlanes' lineVertexPlanes (vertValList x))
          (lineVertexPlanes.map amOf) lane = true ↔
        ∃ i : Fin lines.length,
          lines[i].card = x.card ∧ interCountList lines lines[i] = val4 mb lane ∧
            Intersects lines[i] x := by
    rw [hhit_mem]
    constructor
    · intro h
      have hf := hhit_fin.mp h
      rcases hf with ⟨i, hinter, hcard, hbase⟩
      exact ⟨i, hcard, hbase, hinter⟩
    · intro h
      rcases h with ⟨i, hcard, hbase, hinter⟩
      apply hhit_fin.mpr
      exact ⟨i, hinter, hcard, hbase⟩
  exact tiedPass_of_scanPassPlane_lane hl lineVertexPlanes
    (lineVertexPlanes.map amOf) mb x hxnot hlen hmax hexists hhit hpass

/-- Completeness direction of the same scan reflection: semantic tied-pass implies the
scan-pass bit.  This is the direction needed for no-omission of the certificate scan. -/
theorem scanPassPlane_true_of_indexedTiedPass
    {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (ams : List Nat) (mb : Vec4)
    (x : Finset (Fin 13))
    (hxnot : x ∉ lineVertexPlanes.map fun lv => laneLine lv lane)
    (hlen : (lineVertexPlanes.map fun lv => laneLine lv lane).length ≤ 15)
    (hmax : ∀ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card →
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) ≤ val4 mb lane)
    (hexists : ∃ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card ∧
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) = val4 mb lane)
    (hhit : hitMaxVal (icPlanes' lineVertexPlanes (vertValList x)) ams lane = true ↔
      ∃ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
        ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card ∧
          interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
            ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) = val4 mb lane ∧
          Intersects ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) x)
    (htied : IndexedTiedPass (lineVertexPlanes.map fun lv => laneLine lv lane) x) :
    laneBit (scanPassPlane (fullMask width)
        (icPlanes' lineVertexPlanes (vertValList x)) ams mb) lane = true := by
  let lines : List (Finset (Fin 13)) := lineVertexPlanes.map fun lv => laneLine lv lane
  let cand : List Nat := vertValList x
  let ics : List Nat := icPlanes' lineVertexPlanes cand
  have hcount0 : countVal ics lane = countBoolVal (icVals lineVertexPlanes cand lane) :=
    countVal_icPlanes_eq lineVertexPlanes cand lane
  have hcount1 : countBoolVal (icVals lineVertexPlanes cand lane) =
      intersectsCountList lines x :=
    countBoolVal_icVals_eq_intersectsCount lineVertexPlanes lane x
  have hcount2 : intersectsCountList lines x = interCountList lines x :=
    intersectsCount_eq_interCountList_of_notMem lines x hxnot
  have hcount : countVal ics lane = interCountList lines x := by
    rw [hcount0, hcount1, hcount2]
  have hright :=
    (indexedTiedPass_iff_single_maximum lines x (val4 mb lane) hmax hexists).mp htied
  have hor : countVal ics lane > val4 mb lane ∨
      (countVal ics lane = val4 mb lane ∧ hitMaxVal ics ams lane = false) := by
    rw [hcount]
    rcases hright with ⟨hge, horig⟩
    rcases horig with hne | hnohit
    · left
      omega
    · by_cases heq : interCountList lines x = val4 mb lane
      · right
        constructor
        · exact heq
        · cases hit : hitMaxVal ics ams lane
          · rfl
          · exfalso
            exact hnohit (hhit.mp hit)
      · left
        omega
  have hlics : ics.length ≤ 15 := by
    unfold ics icPlanes'
    simpa [lines] using hlen
  have hform := scanPassPlane_correct hl ics ams mb hlics
  rw [hform]
  simp [hor]

/-- Aligned completeness version: hit interpretation is again derived from per-line
argmax-plane correctness. -/
theorem scanPassPlane_true_of_indexedTiedPass_aligned
    {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (amOf : List Nat → Nat) (mb : Vec4)
    (x : Finset (Fin 13))
    (hxnot : x ∉ lineVertexPlanes.map fun lv => laneLine lv lane)
    (hlen : (lineVertexPlanes.map fun lv => laneLine lv lane).length ≤ 15)
    (hmax : ∀ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card →
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) ≤ val4 mb lane)
    (hexists : ∃ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
      ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]).card = x.card ∧
        interCountList (lineVertexPlanes.map fun lv => laneLine lv lane)
          ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) = val4 mb lane)
    (ham : ∀ lv ∈ lineVertexPlanes,
      (laneBit (amOf lv) lane = true) ↔
        (laneLine lv lane).card = x.card ∧
          interCountList (lineVertexPlanes.map fun lv2 => laneLine lv2 lane)
            (laneLine lv lane) = val4 mb lane)
    (htied : IndexedTiedPass (lineVertexPlanes.map fun lv => laneLine lv lane) x) :
    laneBit (scanPassPlane (fullMask width)
        (icPlanes' lineVertexPlanes (vertValList x))
        (lineVertexPlanes.map amOf) mb) lane = true := by
  let lines : List (Finset (Fin 13)) := lineVertexPlanes.map fun lv => laneLine lv lane
  have hhit0 := hitMaxVal_aligned_iff_exists lineVertexPlanes lane x amOf
    (fun lv => (laneLine lv lane).card = x.card ∧
      interCountList lines (laneLine lv lane) = val4 mb lane) ham
  have hhit_mem :
      hitMaxVal (icPlanes' lineVertexPlanes (vertValList x))
          (lineVertexPlanes.map amOf) lane = true ↔
        ∃ lv ∈ lineVertexPlanes,
          (Intersects (laneLine lv lane) x ∧
            ((laneLine lv lane).card = x.card ∧
              interCountList lines (laneLine lv lane) = val4 mb lane)) := by
    exact hhit0
  have hhit_fin := (exists_laneLine_mem_iff_fin lineVertexPlanes lane
    (fun line => Intersects line x ∧
      (line.card = x.card ∧ interCountList lines line = val4 mb lane)))
  have hhit :
      hitMaxVal (icPlanes' lineVertexPlanes (vertValList x))
          (lineVertexPlanes.map amOf) lane = true ↔
        ∃ i : Fin lines.length,
          lines[i].card = x.card ∧ interCountList lines lines[i] = val4 mb lane ∧
            Intersects lines[i] x := by
    rw [hhit_mem]
    constructor
    · intro h
      have hf := hhit_fin.mp h
      rcases hf with ⟨i, hinter, hcard, hbase⟩
      exact ⟨i, hcard, hbase, hinter⟩
    · intro h
      rcases h with ⟨i, hcard, hbase, hinter⟩
      apply hhit_fin.mpr
      exact ⟨i, hinter, hcard, hbase⟩
  exact scanPassPlane_true_of_indexedTiedPass hl lineVertexPlanes
    (lineVertexPlanes.map amOf) mb x hxnot hlen hmax hexists hhit htied

#print axioms scanPassPlane_true_of_indexedTiedPass_aligned

#print axioms scanPassPlane_true_of_indexedTiedPass

#print axioms tiedPass_of_scanPassPlane_lane_aligned

#print axioms tiedPass_of_scanPassPlane_lane

end BitplaneScanSemanticBridge
