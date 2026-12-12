import BitplaneCardinalityValidation
import BitplaneMaskLaneInput

namespace BitplaneMixedCostValidation

open BitplaneCardinalityValidation BitplaneMaskLaneInput BitplaneLaneGeometry
open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic
open BiglineFamilyBasic SizeInterMaximality

/-- Cost of a line as a function of its cardinality. -/
def costOfSize (size : Nat) : Nat := size * (size - 1) / 2 - 1

/-- Alignment-validating mismatch plane.  Length mismatches are marked invalid on
every in-range lane; equal-length row/size lists accumulate the per-row cardinality
mismatch against the row's own expected size. -/
def rowsSizeDiffAligned (width : Nat) :
    List (List Nat) → List Nat → Nat
  | [], [] => 0
  | lv :: rows, size :: sizes =>
      rowSizeDiff width lv size ||| rowsSizeDiffAligned width rows sizes
  | _, _ => fullMask width

theorem lineCost_eq_costOfSize_of_card {x : Finset (Fin 13)} {size : Nat}
    (h : x.card = size) : lineCost x = costOfSize size := by
  unfold lineCost costOfSize
  rw [h]

/-- Lane-local aligned cardinality validation: when the mismatch plane is false in
this lane, line costs along the represented row list are exactly the costs of the
accompanying size list. -/
theorem map_lineCost_eq_map_costOfSize_of_aligned_lane
    {width lane : Nat} (hlane : lane < width) :
    ∀ (rows : List (List Nat)) (sizes : List Nat),
      (∀ size ∈ sizes, size < 16) →
      laneBit (rowsSizeDiffAligned width rows sizes) lane = false →
      (rows.map fun lv => lineCost (laneLine lv lane)) = sizes.map costOfSize
  | [], [] => by
      intro _ _
      rfl
  | lv :: rows, size :: sizes => by
      intro hall hvalid
      change laneBit (rowSizeDiff width lv size |||
        rowsSizeDiffAligned width rows sizes) lane = false at hvalid
      rw [laneBit_lor] at hvalid
      have hb := Bool.or_eq_false_iff.mp hvalid
      have hcard : (laneLine lv lane).card = size :=
        card_eq_of_rowSizeDiff_lane_false hlane (hall size (by simp)) lv hb.1
      have hhead : lineCost (laneLine lv lane) = costOfSize size :=
        lineCost_eq_costOfSize_of_card hcard
      have htail := map_lineCost_eq_map_costOfSize_of_aligned_lane hlane rows sizes
        (fun s hs => hall s (by simp [hs])) hb.2
      simp [hhead, htail]
  | [], size :: sizes => by
      intro _ hvalid
      change laneBit (fullMask width) lane = false at hvalid
      rw [laneBit_fullMask hlane] at hvalid
      cases hvalid
  | lv :: rows, [] => by
      intro _ hvalid
      change laneBit (fullMask width) lane = false at hvalid
      rw [laneBit_fullMask hlane] at hvalid
      cases hvalid

/-- Whole-plane zero version of aligned cardinality/cost validation. -/
theorem map_lineCost_eq_map_costOfSize_of_aligned_zero
    {width lane : Nat} (hlane : lane < width)
    (rows : List (List Nat)) (sizes : List Nat)
    (hall : ∀ size ∈ sizes, size < 16)
    (hzero : rowsSizeDiffAligned width rows sizes = 0) :
    (rows.map fun lv => lineCost (laneLine lv lane)) = sizes.map costOfSize := by
  have hb := laneBit_false_of_eq_zero _ lane hzero
  exact map_lineCost_eq_map_costOfSize_of_aligned_lane hlane rows sizes hall hb



/-- If a row/size pair occurs in the aligned zip and the validation plane is false
in this lane, the represented line has exactly the paired size. -/
theorem card_eq_of_mem_zip_of_aligned_lane
    {width lane : Nat} (hlane : lane < width) :
    ∀ (rows : List (List Nat)) (sizes : List Nat),
      (∀ size ∈ sizes, size < 16) →
      laneBit (rowsSizeDiffAligned width rows sizes) lane = false →
      ∀ {lv : List Nat} {size : Nat}, (lv, size) ∈ rows.zip sizes →
        (laneLine lv lane).card = size
  | [], [] => by
      intro _ _ lv size hp
      simp at hp
  | lv0 :: rows, size0 :: sizes => by
      intro hall hvalid lv size hp
      change laneBit (rowSizeDiff width lv0 size0 |||
        rowsSizeDiffAligned width rows sizes) lane = false at hvalid
      rw [laneBit_lor] at hvalid
      have hb := Bool.or_eq_false_iff.mp hvalid
      rw [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with hp | hp
      · cases hp
        exact card_eq_of_rowSizeDiff_lane_false hlane (hall size0 (by simp)) lv0 hb.1
      · exact card_eq_of_mem_zip_of_aligned_lane hlane rows sizes
          (fun s hs => hall s (by simp [hs])) hb.2 hp
  | [], size0 :: sizes => by
      intro _ hvalid
      change laneBit (fullMask width) lane = false at hvalid
      rw [laneBit_fullMask hlane] at hvalid
      cases hvalid
  | lv0 :: rows, [] => by
      intro _ hvalid
      change laneBit (fullMask width) lane = false at hvalid
      rw [laneBit_fullMask hlane] at hvalid
      cases hvalid

/-- Whole-plane zero version of pairwise row/size cardinality reflection. -/
theorem card_eq_of_mem_zip_of_aligned_zero
    {width lane : Nat} (hlane : lane < width)
    (rows : List (List Nat)) (sizes : List Nat)
    (hall : ∀ size ∈ sizes, size < 16)
    (hzero : rowsSizeDiffAligned width rows sizes = 0)
    {lv : List Nat} {size : Nat}
    (hp : (lv, size) ∈ rows.zip sizes) :
    (laneLine lv lane).card = size := by
  have hb := laneBit_false_of_eq_zero _ lane hzero
  exact card_eq_of_mem_zip_of_aligned_lane hlane rows sizes hall hb hp

/-- Any row in an equal-length row/size alignment has some paired size in the zip. -/
theorem exists_size_mem_zip_of_mem
    (rows : List (List Nat)) (sizes : List Nat) (hlen : rows.length = sizes.length)
    {lv : List Nat} (hlv : lv ∈ rows) :
    ∃ size, (lv, size) ∈ rows.zip sizes := by
  induction rows generalizing sizes with
  | nil => cases hlv
  | cons r rows ih =>
      cases sizes with
      | nil => simp at hlen
      | cons s sizes =>
          rw [List.zip_cons_cons]
          rw [List.mem_cons] at hlv
          rcases hlv with rfl | htail
          · exact ⟨s, by simp⟩
          · have hlen' : rows.length = sizes.length := by simpa using hlen
            rcases ih sizes hlen' htail with ⟨s2, hs2⟩
            exact ⟨s2, by simp [hs2]⟩

/-- Lane-local aligned cardinality validation also gives an upper bound for every
represented row. -/
theorem card_le_of_mem_of_aligned_lane
    {width lane : Nat} (hlane : lane < width) (bound : Nat) :
    ∀ (rows : List (List Nat)) (sizes : List Nat),
      (∀ size ∈ sizes, size < 16) →
      (∀ size ∈ sizes, size ≤ bound) →
      laneBit (rowsSizeDiffAligned width rows sizes) lane = false →
      ∀ lv ∈ rows, (laneLine lv lane).card ≤ bound
  | [], [] => by
      intro _ _ _ lv hlv
      cases hlv
  | lv0 :: rows, size :: sizes => by
      intro hall hle hvalid lv hlv
      change laneBit (rowSizeDiff width lv0 size |||
        rowsSizeDiffAligned width rows sizes) lane = false at hvalid
      rw [laneBit_lor] at hvalid
      have hb := Bool.or_eq_false_iff.mp hvalid
      have hcard0 : (laneLine lv0 lane).card = size :=
        card_eq_of_rowSizeDiff_lane_false hlane (hall size (by simp)) lv0 hb.1
      rw [List.mem_cons] at hlv
      rcases hlv with rfl | htailmem
      · rw [hcard0]
        exact hle size (by simp)
      · exact card_le_of_mem_of_aligned_lane hlane bound rows sizes
          (fun s hs => hall s (by simp [hs])) (fun s hs => hle s (by simp [hs])) hb.2 lv htailmem
  | [], size :: sizes => by
      intro _ _ hvalid
      change laneBit (fullMask width) lane = false at hvalid
      rw [laneBit_fullMask hlane] at hvalid
      cases hvalid
  | lv0 :: rows, [] => by
      intro _ _ hvalid
      change laneBit (fullMask width) lane = false at hvalid
      rw [laneBit_fullMask hlane] at hvalid
      cases hvalid

/-- Size dominance of the candidate follows directly from a validated size profile:
no represented existing line can be larger than every size-table entry's bound. -/
theorem sizeDominates_of_aligned_zero
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (sizes : List Nat) {x : Finset (Fin 13)}
    (hall : ∀ size ∈ sizes, size < 16)
    (hle : ∀ size ∈ sizes, size ≤ x.card)
    (hzero : rowsSizeDiffAligned width I.lineVertexPlanes sizes = 0) :
    SizeDominates I.Fset x := by
  intro m hm
  rw [← I.lines_toFinset] at hm
  have hmLines : m ∈ I.lines := List.mem_toFinset.mp hm
  rw [LaneInput.lines, List.mem_map] at hmLines
  rcases hmLines with ⟨lv, hlv, rfl⟩
  have hb := laneBit_false_of_eq_zero _ I.lane hzero
  exact card_le_of_mem_of_aligned_lane hl x.card I.lineVertexPlanes sizes hall hle hb lv hlv

/-- Pair legality rules out self-membership for big lines. -/
theorem not_mem_of_pairLegal_of_card_ge3
    (F : Finset (Finset (Fin 13))) {x : Finset (Fin 13)}
    (hpairLegal : ∀ m ∈ F, (x ∩ m).card ≤ 1)
    (hxcard : 3 ≤ x.card) :
    x ∉ F := by
  intro hx
  have h := hpairLegal x hx
  rw [Finset.inter_self] at h
  omega


/-- A false aligned-validation bit also proves that the row and size lists have the
same length: any terminal length mismatch is marked by the full plane. -/
theorem length_eq_of_aligned_lane_false
    {width lane : Nat} (hlane : lane < width) :
    ∀ (rows : List (List Nat)) (sizes : List Nat),
      laneBit (rowsSizeDiffAligned width rows sizes) lane = false →
      rows.length = sizes.length
  | [], [] => by
      intro _
      rfl
  | lv :: rows, size :: sizes => by
      intro hvalid
      change laneBit (rowSizeDiff width lv size |||
        rowsSizeDiffAligned width rows sizes) lane = false at hvalid
      rw [laneBit_lor] at hvalid
      have hb := Bool.or_eq_false_iff.mp hvalid
      have htail := length_eq_of_aligned_lane_false hlane rows sizes hb.2
      simp [htail]
  | [], size :: sizes => by
      intro hvalid
      change laneBit (fullMask width) lane = false at hvalid
      rw [laneBit_fullMask hlane] at hvalid
      cases hvalid
  | lv :: rows, [] => by
      intro hvalid
      change laneBit (fullMask width) lane = false at hvalid
      rw [laneBit_fullMask hlane] at hvalid
      cases hvalid

/-- A strictly smaller validated size profile proves that no existing line is tied
with the candidate size. -/
theorem no_tied_of_aligned_zero
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (sizes : List Nat) {x : Finset (Fin 13)}
    (hall : ∀ size ∈ sizes, size < 16)
    (hlt : ∀ size ∈ sizes, size < x.card)
    (hzero : rowsSizeDiffAligned width I.lineVertexPlanes sizes = 0) :
    ∀ m ∈ I.Fset, m.card ≠ x.card := by
  intro m hm
  rw [← I.lines_toFinset] at hm
  have hmLines : m ∈ I.lines := List.mem_toFinset.mp hm
  rw [LaneInput.lines, List.mem_map] at hmLines
  rcases hmLines with ⟨lv, hlv, rfl⟩
  have hb := laneBit_false_of_eq_zero _ I.lane hzero
  have hlen := length_eq_of_aligned_lane_false hl I.lineVertexPlanes sizes hb
  rcases exists_size_mem_zip_of_mem I.lineVertexPlanes sizes hlen hlv with ⟨sz, hp⟩
  have hcard := card_eq_of_mem_zip_of_aligned_zero hl I.lineVertexPlanes sizes hall hzero hp
  have hszlt := hlt sz (List.of_mem_zip hp).2
  rw [hcard]
  omega

/-- Semantic family cost is exactly determined by a validated size profile. -/
theorem familyCost_eq_sizeCostSum_of_aligned_zero
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (sizes : List Nat)
    (hall : ∀ size ∈ sizes, size < 16)
    (hzero : rowsSizeDiffAligned width I.lineVertexPlanes sizes = 0) :
    familyCost I.Fset = (sizes.map costOfSize).sum := by
  have hmap := map_lineCost_eq_map_costOfSize_of_aligned_zero hl
    I.lineVertexPlanes sizes hall hzero
  unfold familyCost
  rw [← I.lines_toFinset, List.sum_toFinset _ I.lines_nodup]
  congr 1
  unfold LaneInput.lines
  rw [List.map_map]
  exact hmap

/-- The mixed-size cost cap follows from the validated size profile and the candidate
cardinality.  In generated shards the final arithmetic inequality is a tiny concrete
`decide` over the shard's fixed size table. -/
theorem costOk_of_aligned_profile
    {width : Nat} (I : LaneInput) (hl : I.lane < width)
    (sizes : List Nat) {x : Finset (Fin 13)}
    (hall : ∀ size ∈ sizes, size < 16)
    (hzero : rowsSizeDiffAligned width I.lineVertexPlanes sizes = 0)
    (hbound : lineCost x + (sizes.map costOfSize).sum ≤ 23) :
    lineCost x + familyCost I.Fset ≤ 23 := by
  rw [familyCost_eq_sizeCostSum_of_aligned_zero I hl sizes hall hzero]
  exact hbound

#print axioms map_lineCost_eq_map_costOfSize_of_aligned_zero
#print axioms card_eq_of_mem_zip_of_aligned_zero
#print axioms exists_size_mem_zip_of_mem
#print axioms length_eq_of_aligned_lane_false
#print axioms no_tied_of_aligned_zero
#print axioms sizeDominates_of_aligned_zero
#print axioms not_mem_of_pairLegal_of_card_ge3
#print axioms familyCost_eq_sizeCostSum_of_aligned_zero
#print axioms costOk_of_aligned_profile

end BitplaneMixedCostValidation
