import BitplaneUniformScanBridge
import BitplaneCardinality

namespace BitplaneTiedScanBridge

open BitplaneMaskLaneInput BitplaneLaneGeometry BitplaneScanInsertionBridge
open BitplaneScanLogic BitplaneCount4 BitplaneCompare4 SizeInterListModel
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic BitplaneCardinality
open E19Atomic E19AtomicMask E19Sat

/-- Combined lane-wise argmax plane for mixed sizes: the line must both have candidate
size and attain the maximum base count among tied lines. -/
def tiedArgmaxPlane (width : Nat) (lv : List Nat) (size : Nat) (base mb : Vec4) : Nat :=
  (eq4 (fullMask width) base mb) &&& sizeTiePlane width lv size

theorem laneBit_tiedArgmaxPlane_correct {width lane size : Nat} (hl : lane < width)
    (hs : size < 16) (lv : List Nat) (base mb : Vec4) :
    laneBit (tiedArgmaxPlane width lv size base mb) lane = true ↔
      (val4 base lane = val4 mb lane ∧ (laneLine lv lane).card = size) := by
  unfold tiedArgmaxPlane
  rw [laneBit_land, Bool.and_eq_true]
  constructor
  · intro h
    rcases h with ⟨heq, htie⟩
    rw [eq4_correct hl] at heq
    rw [sizeTiePlane_correct hl hs] at htie
    exact ⟨of_decide_eq_true heq, of_decide_eq_true htie⟩
  · intro h
    constructor
    · rw [eq4_correct hl]
      simp [h.1]
    · rw [sizeTiePlane_correct hl hs]
      simp [h.2]

/-- Per-line consistency requirement for mixed-size argmax planes. -/
def tiedMaxLineConsistent (base mb : Vec4) (am lane : Nat) (line : Finset (Fin 13))
    (size : Nat) : Prop :=
  (line.card = size → val4 base lane ≤ val4 mb lane) ∧
    (laneBit am lane = true ↔ val4 base lane = val4 mb lane ∧ line.card = size)

/-- Kernel-checkable validation of a mixed-size argmax plane: base never exceeds the
proposed maximum, and the supplied argmax plane is bitwise identical to the combined
base-equality/size-tie circuit. -/
theorem tiedMaxLineConsistent_of_validation {width lane size : Nat} (hl : lane < width)
    (hs : size < 16) (lv : List Nat) (base mb : Vec4) (am : Nat)
    (hgt : gt4 (fullMask width) base mb = 0)
    (hxor : (am ^^^ tiedArgmaxPlane width lv size base mb) = 0) :
    tiedMaxLineConsistent base mb am lane (laneLine lv lane) size := by
  have hgtlane := laneBit_false_of_eq_zero _ lane hgt
  rw [gt4_correct hl base mb] at hgtlane
  have hle : val4 base lane ≤ val4 mb lane := by
    by_contra hn
    have hg : val4 base lane > val4 mb lane := by omega
    simp [hg] at hgtlane
  have hbits := laneBit_eq_of_xor_eq_zero am (tiedArgmaxPlane width lv size base mb) lane hxor
  have hcorrect := laneBit_tiedArgmaxPlane_correct hl hs lv base mb
  constructor
  · intro _
    exact hle
  · constructor
    · intro ham
      have hb : laneBit (tiedArgmaxPlane width lv size base mb) lane = true := by
        rw [← hbits, ham]
      exact hcorrect.mp hb
    · intro hsem
      have hb : laneBit (tiedArgmaxPlane width lv size base mb) lane = true :=
        hcorrect.mpr hsem
      rw [hbits]
      exact hb

/-- Mixed-size scan integration.  Unlike the uniform pure-triple version, no cardinality
homogeneity is assumed: size-tie information is carried by the argmax planes. -/
theorem LaneInput.scanInsertionOK_of_tied_scanPassPlane_lane
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (amOf : List Nat → Nat) (baseOf : List Nat → Vec4) (mb : Vec4) (x : Finset (Fin 13))
    (hxnotFinset : x ∉ I.Fset)
    (hxnot : x ∉ I.lines)
    (hlen : I.lines.length ≤ 15)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hpairLegal : ∀ m ∈ I.Fset, (x ∩ m).card ≤ 1)
    (hcostOk : lineCost x + familyCost I.Fset ≤ 23)
    (hsizeMax : SizeDominates I.Fset x)
    (hbasecorrect : ∀ lv ∈ I.lineVertexPlanes,
      val4 (baseOf lv) I.lane =
        interCountList I.lines (laneLine lv I.lane))
    (htiedcons : ∀ lv ∈ I.lineVertexPlanes,
      tiedMaxLineConsistent (baseOf lv) mb (amOf lv) I.lane (laneLine lv I.lane) x.card)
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
    have hcons := htiedcons _ hlv
    have hbase := hbasecorrect _ hlv
    change interCountList (I.lineVertexPlanes.map fun lv => laneLine lv I.lane)
        ((I.lineVertexPlanes.map fun lv => laneLine lv I.lane)[i.val]'himap) ≤ val4 mb I.lane
    rw [hm]
    change interCountList I.lines (laneLine (I.lineVertexPlanes[i.val]) I.lane) ≤ val4 mb I.lane
    rw [← hbase]
    exact hcons.1 (by
      have hmtie : (laneLine (I.lineVertexPlanes[i.val]) I.lane).card = x.card := by
        rw [← hm]
        exact _htie
      exact hmtie)
  have hexists : ∃ i : Fin I.lines.length,
      (I.lines[i]).card = x.card ∧ interCountList I.lines I.lines[i] = val4 mb I.lane := by
    have ha := exists_laneBit_true_of_foldOr_eq_full hl (I.lineVertexPlanes.map amOf) hfull
    rcases ha with ⟨a, ha_mem, ha_bit⟩
    rw [List.mem_map] at ha_mem
    rcases ha_mem with ⟨lv, hlv, rfl⟩
    have hcons := htiedcons lv hlv
    have hbaseeq : val4 (baseOf lv) I.lane = val4 mb I.lane ∧ (laneLine lv I.lane).card = x.card :=
      (hcons.2).mp ha_bit
    have hbasecorr := hbasecorrect lv hlv
    have hmemP : ∃ lv2 ∈ I.lineVertexPlanes,
        ((laneLine lv2 I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv2 I.lane) = val4 mb I.lane) := by
      exact ⟨lv, hlv, hbaseeq.2, by rw [← hbasecorr, hbaseeq.1]⟩
    exact (exists_laneLine_mem_iff_fin I.lineVertexPlanes I.lane
      (fun line => line.card = x.card ∧ interCountList I.lines line = val4 mb I.lane)).mp hmemP
  have ham : ∀ lv ∈ I.lineVertexPlanes,
      (laneBit (amOf lv) I.lane = true) ↔
        (laneLine lv I.lane).card = x.card ∧
          interCountList I.lines (laneLine lv I.lane) = val4 mb I.lane := by
    intro lv hlv
    have hcons := htiedcons lv hlv
    have hbasecorr := hbasecorrect lv hlv
    constructor
    · intro hb
      have hboth := (hcons.2).mp hb
      exact ⟨hboth.2, by rw [← hbasecorr]; exact hboth.1⟩
    · intro hboth
      apply (hcons.2).mpr
      constructor
      · rw [hbasecorr]
        exact hboth.2
      · exact hboth.1
  exact LaneInput.scanInsertionOK_of_scanPassPlane_lane I hl amOf mb x
    hxnotFinset hxnot hlen hsizeOk hpairLegal hcostOk hsizeMax hmax hexists ham hpass

#print axioms laneBit_tiedArgmaxPlane_correct
#print axioms tiedMaxLineConsistent_of_validation
#print axioms LaneInput.scanInsertionOK_of_tied_scanPassPlane_lane

end BitplaneTiedScanBridge
