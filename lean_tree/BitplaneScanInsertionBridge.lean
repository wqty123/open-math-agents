import BitplaneScanSemanticBridge
import SizeInterScanSemantics

namespace BitplaneScanInsertionBridge

open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 BitplaneLaneGeometry BitplaneScanSemanticBridge
open SizeInterListModel SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic

/-- Finset-level consequence of one reflected scan-pass lane: the lane's bitplane
success implies the semantic tied-pass comparison for the represented family. -/
theorem tiedPass_of_scanPassPlane_lane_aligned_finset
    {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (amOf : List Nat → Nat) (mb : Vec4)
    (lines : List (Finset (Fin 13))) (Fset : Finset (Finset (Fin 13))) (x : Finset (Fin 13))
    (hlines : lines = lineVertexPlanes.map fun lv => laneLine lv lane)
    (hxnot : x ∉ lines)
    (hlen : lines.length ≤ 15)
    (hnd : lines.Nodup) (hset : lines.toFinset = Fset)
    (hmax : ∀ i : Fin lines.length,
      (lines[i]).card = x.card → interCountList lines lines[i] ≤ val4 mb lane)
    (hexists : ∃ i : Fin lines.length,
      (lines[i]).card = x.card ∧ interCountList lines lines[i] = val4 mb lane)
    (ham : ∀ lv ∈ lineVertexPlanes,
      (laneBit (amOf lv) lane = true) ↔
        (laneLine lv lane).card = x.card ∧
          interCountList lines (laneLine lv lane) = val4 mb lane)
    (hpass : laneBit (scanPassPlane (fullMask width)
        (icPlanes' lineVertexPlanes (vertValList x))
        (lineVertexPlanes.map amOf) mb) lane = true) :
    TiedPass Fset x := by
  subst lines
  have hi := tiedPass_of_scanPassPlane_lane_aligned hl lineVertexPlanes amOf mb x
    hxnot hlen hmax hexists ham hpass
  exact (indexedTiedPass_iff_tiedPass _ Fset x hnd hset).mp hi

/-- Package the reflected arithmetic comparison with the separately reflected size,
legality, cost, and size-maximality facts into the exact scan-insertion contract. -/
theorem scanInsertionOK_of_scanPassPlane_lane_aligned
    {width lane : Nat} (hl : lane < width)
    (lineVertexPlanes : List (List Nat)) (amOf : List Nat → Nat) (mb : Vec4)
    (lines : List (Finset (Fin 13))) (Fset : Finset (Finset (Fin 13))) (x : Finset (Fin 13))
    (hlines : lines = lineVertexPlanes.map fun lv => laneLine lv lane)
    (hxnotFinset : x ∉ Fset)
    (hxnot : x ∉ lines)
    (hlen : lines.length ≤ 15)
    (hnd : lines.Nodup) (hset : lines.toFinset = Fset)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hpairLegal : ∀ m ∈ Fset, (x ∩ m).card ≤ 1)
    (hcostOk : lineCost x + familyCost Fset ≤ 23)
    (hsizeMax : SizeDominates Fset x)
    (hmax : ∀ i : Fin lines.length,
      (lines[i]).card = x.card → interCountList lines lines[i] ≤ val4 mb lane)
    (hexists : ∃ i : Fin lines.length,
      (lines[i]).card = x.card ∧ interCountList lines lines[i] = val4 mb lane)
    (ham : ∀ lv ∈ lineVertexPlanes,
      (laneBit (amOf lv) lane = true) ↔
        (laneLine lv lane).card = x.card ∧
          interCountList lines (laneLine lv lane) = val4 mb lane)
    (hpass : laneBit (scanPassPlane (fullMask width)
        (icPlanes' lineVertexPlanes (vertValList x))
        (lineVertexPlanes.map amOf) mb) lane = true) :
    ScanInsertionOK Fset x := by
  exact {
    notMem := hxnotFinset
    sizeOk := hsizeOk
    pairLegal := hpairLegal
    costOk := hcostOk
    sizeMax := hsizeMax
    tiedPass := tiedPass_of_scanPassPlane_lane_aligned_finset hl lineVertexPlanes amOf mb
      lines Fset x hlines hxnot hlen hnd hset hmax hexists ham hpass
  }

#print axioms tiedPass_of_scanPassPlane_lane_aligned_finset
#print axioms scanInsertionOK_of_scanPassPlane_lane_aligned

end BitplaneScanInsertionBridge
