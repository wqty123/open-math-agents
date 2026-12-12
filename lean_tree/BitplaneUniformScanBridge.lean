import BitplaneMaskLaneInput

namespace BitplaneUniformScanBridge

open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanInsertionBridge
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic
open E19Atomic E19AtomicMask E19Sat

/-- Uniform-size scan integration.  If every represented existing line has the same
cardinality as the candidate, once-per-batch maximum/argmax validations are enough to
derive all maximum hypotheses and the per-line hit specification.  This is exactly the
situation of the dominant pure-triple scan classes. -/
theorem LaneInput.scanInsertionOK_of_uniform_scanPassPlane_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (amOf : List Nat → Nat) (baseOf : List Nat → Vec4) (mb : Vec4) (x : Finset (Fin 13))
    (hxnotFinset : x ∉ I.Fset)
    (hxnot : x ∉ I.lines)
    (hlen : I.lines.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1)
    (hcostOk : lineCost x + familyCost I.Fset ≤ 23)
    (hsizeMax : SizeDominates I.Fset x)
    (huniform : ∀ lv ∈ I.lineVertexPlanes, (laneLine lv I.lane).card = x.card)
    (hbasecorrect : ∀ lv ∈ I.lineVertexPlanes,
      val4 (baseOf lv) I.lane =
        interCountList I.lines (laneLine lv I.lane))
    (hmaxcons : ∀ lv ∈ I.lineVertexPlanes,
      maxLineConsistent (baseOf lv) mb (amOf lv) I.lane)
    (hfull : foldOr (I.lineVertexPlanes.map amOf) = fullMask width)
    (hpass : laneBit (scanPassPlane (fullMask width)
        (icPlanes' I.lineVertexPlanes (vertValList x))
        (I.lineVertexPlanes.map amOf) mb) I.lane = true) :
    ScanInsertionOK I.Fset x := by
  have hmax : ∀ i : Fin I.lines.length,
      (I.lines[i]).card = x.card → interCountList I.lines I.lines[i] ≤ val4 mb I.lane := by
    intro i _htie
    have himap : i.val < (I.lineVertexPlanes.map fun lv => laneLine lv I.lane).length := by
      simpa [LaneInput.lines] using i.isLt
    have hm := List.getElem_map (fun lv => laneLine lv I.lane)
      (l := I.lineVertexPlanes) (i := i.val) (h := himap)
    have hi0 : i.val < I.lineVertexPlanes.length := by
      simpa using himap
    have hlv : I.lineVertexPlanes[i.val] ∈ I.lineVertexPlanes := List.getElem_mem hi0
    have hcons := hmaxcons _ hlv
    have hbase := hbasecorrect _ hlv
    change interCountList (I.lineVertexPlanes.map fun lv => laneLine lv I.lane)
        ((I.lineVertexPlanes.map fun lv => laneLine lv I.lane)[i.val]'himap) ≤ val4 mb I.lane
    rw [hm]
    change interCountList I.lines (laneLine (I.lineVertexPlanes[i.val]) I.lane) ≤ val4 mb I.lane
    rw [← hbase]
    exact hcons.1
  have hexists : ∃ i : Fin I.lines.length,
      (I.lines[i]).card = x.card ∧ interCountList I.lines I.lines[i] = val4 mb I.lane := by
    have ha := exists_laneBit_true_of_foldOr_eq_full hl (I.lineVertexPlanes.map amOf) hfull
    rcases ha with ⟨a, ha_mem, ha_bit⟩
    rw [List.mem_map] at ha_mem
    rcases ha_mem with ⟨lv, hlv, rfl⟩
    have hcons := hmaxcons lv hlv
    have hbaseeq : val4 (baseOf lv) I.lane = val4 mb I.lane := (hcons.2).mp ha_bit
    have hbasecorr := hbasecorrect lv hlv
    have hcard := huniform lv hlv
    have hmemP : ∃ lv2 ∈ I.lineVertexPlanes,
        ((laneLine lv2 I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv2 I.lane) = val4 mb I.lane) := by
      exact ⟨lv, hlv, hcard, by rw [← hbasecorr, hbaseeq]⟩
    have hf := (exists_laneLine_mem_iff_fin I.lineVertexPlanes I.lane
      (fun line => line.card = x.card ∧ interCountList I.lines line = val4 mb I.lane)).mp hmemP
    rcases hf with ⟨i, hcardi, hbasei⟩
    exact ⟨i, hcardi, hbasei⟩
  have ham : ∀ lv ∈ I.lineVertexPlanes,
      (laneBit (amOf lv) I.lane = true) ↔
        (laneLine lv I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv I.lane) = val4 mb I.lane := by
    intro lv hlv
    have hcard := huniform lv hlv
    have hcons := hmaxcons lv hlv
    have hbasecorr := hbasecorrect lv hlv
    constructor
    · intro hb
      exact ⟨hcard, by rw [← hbasecorr]; exact (hcons.2).mp hb⟩
    · intro hboth
      apply (hcons.2).mpr
      rw [hbasecorr]
      exact hboth.2
  exact LaneInput.scanInsertionOK_of_scanPassPlane_lane I hl amOf mb x
    hxnotFinset hxnot hlen hsizeOk hpairLegal hcostOk hsizeMax hmax hexists ham hpass

#print axioms LaneInput.scanInsertionOK_of_uniform_scanPassPlane_lane

end BitplaneUniformScanBridge
