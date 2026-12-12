import BitplaneMixedCostValidation

namespace BitplaneFamilyValidity

open BitplaneCount4 BitplaneCompare4 BitplaneCardinality BitplaneCardinalityValidation
open BitplaneScanLogic BitplaneLaneGeometry BiglineFamilyBasic BitplaneMaskLaneInput BitplaneMixedCostValidation

/-- Unordered row-index pairs, in the exact order used by generated validity shards. -/
def rowIndexPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    (List.range' (i+1) (n-i-1)).map fun j => (i,j)

theorem mem_rowIndexPairs {n i j : Nat} :
    (i, j) ∈ rowIndexPairs n ↔ i < n ∧ i < j ∧ j < n := by
  unfold rowIndexPairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hb⟩
    rw [List.mem_range] at ha
    rw [List.mem_map] at hb
    rcases hb with ⟨b, hb, hab⟩
    rw [List.mem_range'] at hb
    rcases hb with ⟨t, ht, rfl⟩
    have hi : a = i := congrArg Prod.fst hab
    have hj : a + 1 + 1 * t = j := congrArg Prod.snd hab
    omega
  · rintro ⟨hin, hij, hjn⟩
    refine ⟨i, ?_, ?_⟩
    · rw [List.mem_range]; exact hin
    · rw [List.mem_map]
      refine ⟨j, ?_, rfl⟩
      rw [List.mem_range']
      refine ⟨j-i-1, ?_, ?_⟩
      · omega
      · omega

/-- Vertex-wise intersection planes of two rows. -/
def commonVertexPlanes (lv1 lv2 : List Nat) : List Nat :=
  (List.finRange 13).map fun v => (lv1.getD v.val 0) &&& (lv2.getD v.val 0)

theorem countVal_commonVertexPlanes_eq_card_inter
    (lv1 lv2 : List Nat) (lane : Nat) :
    countVal (commonVertexPlanes lv1 lv2) lane =
      ((laneLine lv1 lane) ∩ (laneLine lv2 lane)).card := by
  have hcv : countVal (commonVertexPlanes lv1 lv2) lane =
      List.countP (fun (v : Fin 13) => laneBit ((lv1.getD v.val 0) &&& (lv2.getD v.val 0)) lane) (List.finRange 13) := by
    exact (countP_eq_sum_bval (fun (v : Fin 13) => laneBit ((lv1.getD v.val 0) &&& (lv2.getD v.val 0)) lane) (List.finRange 13)).symm
  rw [hcv]
  unfold laneLine
  have hu : (Finset.univ : Finset (Fin 13)) = (List.finRange 13).toFinset := by simp
  rw [hu]
  have hconv :
      List.countP (fun (v : Fin 13) => laneBit ((lv1.getD v.val 0) &&& (lv2.getD v.val 0)) lane) (List.finRange 13) =
        List.countP (fun (v : Fin 13) => decide (laneBit ((lv1.getD v.val 0) &&& (lv2.getD v.val 0)) lane = true)) (List.finRange 13) := by
    apply List.countP_congr
    intro v hv
    cases hb : laneBit ((lv1.getD v.val 0) &&& (lv2.getD v.val 0)) lane <;> simp [hb]
  have hintercount :
      List.countP (fun (v : Fin 13) => laneBit ((lv1.getD v.val 0) &&& (lv2.getD v.val 0)) lane) (List.finRange 13) =
        ((List.finRange 13).toFinset.filter fun v =>
          laneBit (lv1.getD v.val 0) lane = true ∧ laneBit (lv2.getD v.val 0) lane = true).card := by
    rw [hconv]
    have hpred :
        (fun (v : Fin 13) => decide (laneBit ((lv1.getD v.val 0) &&& (lv2.getD v.val 0)) lane = true)) =
        (fun (v : Fin 13) => decide (laneBit (lv1.getD v.val 0) lane = true ∧ laneBit (lv2.getD v.val 0) lane = true)) := by
      funext v
      rw [laneBit_land]
      cases hb1 : laneBit (lv1.getD v.val 0) lane <;> cases hb2 : laneBit (lv2.getD v.val 0) lane <;> simp [hb1, hb2]
    rw [hpred]
    exact (List.Nodup.card_eq_countP
      (P := fun v : Fin 13 => laneBit (lv1.getD v.val 0) lane = true ∧ laneBit (lv2.getD v.val 0) lane = true)
      (List.nodup_finRange 13)).symm
  rw [hintercount]
  congr 1
  ext v
  simp [mem_laneLine]

/-- Plane that is hot exactly where two rows intersect in more than one vertex. -/
def rowInterGt1Plane (width full : Nat) (lv1 lv2 : List Nat) : Nat :=
  gt4 full (count4 (commonVertexPlanes lv1 lv2)) (constVec4 width 1)

theorem laneBit_rowInterGt1Plane {width lane : Nat} (hl : lane < width)
    (lv1 lv2 : List Nat) :
    laneBit (rowInterGt1Plane width (fullMask width) lv1 lv2) lane =
      decide (((laneLine lv1 lane) ∩ (laneLine lv2 lane)).card > 1) := by
  unfold rowInterGt1Plane
  rw [gt4_correct hl]
  have hlen : (commonVertexPlanes lv1 lv2).length ≤ 15 := by simp [commonVertexPlanes]
  rw [count4_correct_of_length_le_15 _ lane hlen, countVal_commonVertexPlanes_eq_card_inter,
    val4_constVec4 hl (by decide : 1 < 16)]

/-- Accumulated pairwise-linearity violation plane for a row family. -/
def familyLinearBadPlane (width full : Nat) (rows : List (List Nat)) : Nat :=
  foldOr ((rowIndexPairs rows.length).map fun ij =>
    rowInterGt1Plane width full (rows.getD ij.1 []) (rows.getD ij.2 []))

theorem row_pair_inter_le_one_of_linear_zero
    {width lane : Nat} (hl : lane < width)
    (rows : List (List Nat))
    (hzero : familyLinearBadPlane width (fullMask width) rows = 0)
    {i j : Nat} (hij : i < j) (hj : j < rows.length) :
    ((laneLine (rows.getD i []) lane) ∩ (laneLine (rows.getD j []) lane)).card ≤ 1 := by
  have hp : (i,j) ∈ rowIndexPairs rows.length := mem_rowIndexPairs.mpr ⟨by omega, hij, hj⟩
  have hz := laneBit_false_of_eq_zero _ lane hzero
  unfold familyLinearBadPlane at hz
  rw [laneBit_foldOr] at hz
  have hfalse : laneBit (rowInterGt1Plane width (fullMask width)
      (rows.getD i []) (rows.getD j [])) lane = false := by
    by_contra hn
    cases hb : laneBit (rowInterGt1Plane width (fullMask width)
      (rows.getD i []) (rows.getD j [])) lane
    · exact hn hb
    · have hany : (((rowIndexPairs rows.length).map fun ij =>
          rowInterGt1Plane width (fullMask width) (rows.getD ij.1 []) (rows.getD ij.2 [])).any
          fun x => laneBit x lane) = true := by
        apply List.any_eq_true.mpr
        exact ⟨_, List.mem_map.mpr ⟨(i,j), hp, rfl⟩, hb⟩
      rw [hany] at hz
      cases hz
  rw [laneBit_rowInterGt1Plane hl] at hfalse
  by_contra hgt
  simp at hfalse
  exact hgt hfalse

/-- Semantic pairwise-linearity consequence for the finset represented at one lane. -/
theorem linear_of_familyLinearBadPlane_zero
    {width lane : Nat} (hl : lane < width)
    (rows : List (List Nat)) (lines : List (Finset (Fin 13))) (Fset : Finset (Finset (Fin 13)))
    (hlines : lines = rows.map fun lv => laneLine lv lane)
    (hset : lines.toFinset = Fset)
    (hzero : familyLinearBadPlane width (fullMask width) rows = 0) :
    ∀ a ∈ Fset, ∀ b ∈ Fset, a ≠ b → (a ∩ b).card ≤ 1 := by
  intro a ha b hb hne
  rw [← hset] at ha hb
  rw [List.mem_toFinset] at ha hb
  rw [hlines, List.mem_map] at ha hb
  rcases ha with ⟨lva, hla, rfl⟩
  rcases hb with ⟨lvb, hlb, rfl⟩
  -- Choose row indices for the two representatives.
  have hia : ∃ i : Fin rows.length, rows.getD i.val [] = lva := by
    rcases List.mem_iff_getElem.mp hla with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, List.getD_eq_getElem rows [] hi⟩
  have hib : ∃ j : Fin rows.length, rows.getD j.val [] = lvb := by
    rcases List.mem_iff_getElem.mp hlb with ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, List.getD_eq_getElem rows [] hj⟩
  rcases hia with ⟨i, hi⟩
  rcases hib with ⟨j, hj⟩
  rw [← hi, ← hj]
  have hijne : i.val ≠ j.val := by
    intro heq
    apply hne
    rw [heq] at hi
    rw [← hi, ← hj]
  cases lt_or_gt_of_ne hijne with
  | inl hlt =>
      exact row_pair_inter_le_one_of_linear_zero hl rows hzero hlt j.isLt
  | inr hgt =>
      have hle := row_pair_inter_le_one_of_linear_zero hl rows hzero hgt i.isLt
      rw [Finset.inter_comm] at hle
      exact hle


/-- Full lane-local `ValidBigline` reflection for a bitplane row family.
The generated shard only has to validate exact aligned row sizes and pairwise
linearity; size range and cost then follow from the fixed size table. -/
theorem validBigline_of_aligned_linear_zero
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (sizes : List Nat)
    (hsizeTable : ∀ size ∈ sizes, 3 ≤ size ∧ size ≤ 5)
    (hcostTable : (sizes.map costOfSize).sum ≤ 23)
    (hsizeValid : rowsSizeDiffAligned width I.lineVertexPlanes sizes = 0)
    (hlinearValid : familyLinearBadPlane width (fullMask width) I.lineVertexPlanes = 0) :
    ValidBigline I.Fset := by
  have hall16 : ∀ size ∈ sizes, size < 16 := by
    intro size hs
    have hb := hsizeTable size hs
    omega
  have hbzero := laneBit_false_of_eq_zero _ I.lane hsizeValid
  have hlen := length_eq_of_aligned_lane_false hl I.lineVertexPlanes sizes hbzero
  have hsr : SizeRange I.Fset := by
    intro m hm
    rw [← I.lines_toFinset] at hm
    have hmLines : m ∈ I.lines := List.mem_toFinset.mp hm
    rw [LaneInput.lines, List.mem_map] at hmLines
    rcases hmLines with ⟨lv, hlv, rfl⟩
    rcases exists_size_mem_zip_of_mem I.lineVertexPlanes sizes hlen hlv with ⟨sz, hp⟩
    have hcard := card_eq_of_mem_zip_of_aligned_zero hl I.lineVertexPlanes sizes hall16 hsizeValid hp
    have hb := hsizeTable sz (List.of_mem_zip hp).2
    rw [hcard]
    exact hb
  have hlin : LinearFamily I.Fset := by
    exact linear_of_familyLinearBadPlane_zero hl I.lineVertexPlanes I.lines I.Fset rfl
      I.lines_toFinset hlinearValid
  have hcost : familyCost I.Fset ≤ 23 := by
    rw [familyCost_eq_sizeCostSum_of_aligned_zero I hl sizes hall16 hsizeValid]
    exact hcostTable
  exact ⟨hsr, hlin, hcost⟩

#print axioms BitplaneFamilyValidity.validBigline_of_aligned_linear_zero

#print axioms BitplaneFamilyValidity.linear_of_familyLinearBadPlane_zero

end BitplaneFamilyValidity
