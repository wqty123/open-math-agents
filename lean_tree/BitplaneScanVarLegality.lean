import BitplaneFamilyValidity
import BitplaneLegalityBridge

namespace BitplaneScanVarLegality

open BitplaneCount4 BitplaneCompare4 BitplaneCardinality BitplaneCardinalityValidation
open BitplaneScanLogic BitplaneLaneGeometry BiglineFamilyBasic BitplaneMaskLaneInput
open BitplaneMixedCostValidation BitplaneFamilyValidity BitplaneLegalityBridge

/-- All unordered vertex pairs, in the same order as generated edge-variable scan shards. -/
def pairListAll13 : List (Nat × Nat) := BitplaneFamilyValidity.rowIndexPairs 13

/-- Candidate-aware illegality plane: a pair is bad only when both vertices belong to
the lane-varying candidate and some existing row contains both. -/
def illegalVarPlane (rows : List (List Nat)) (cv : List Nat) : Nat :=
  foldOr (pairListAll13.map fun p =>
    (cv.getD p.1 0) &&& (cv.getD p.2 0) &&& conflictPlane rows p.1 p.2)

theorem laneBit_false_of_foldOr_any_false (bits : List Nat) (lane : Nat)
    (h : laneBit (foldOr bits) lane = false) :
    (bits.any fun x => laneBit x lane) = false := by
  rw [laneBit_foldOr] at h
  exact h

/-- Direct semantic reflection of candidate-aware illegality: if the plane is clear,
no represented parent row can share two distinct vertices with the candidate row. -/
theorem pairLegal_of_illegalVarPlane_lane_false
    (rows : List (List Nat)) (cv : List Nat) (lane : Nat)
    (lines : List (Finset (Fin 13))) (Fset : Finset (Finset (Fin 13)))
    (hlines : lines = rows.map fun lv => laneLine lv lane)
    (hset : lines.toFinset = Fset)
    (hlegal : laneBit (illegalVarPlane rows cv) lane = false) :
    ∀ m ∈ Fset, ((laneLine cv lane) ∩ m).card ≤ 1 := by
  intro m hm
  apply Finset.card_le_one.mpr
  intro a ha b hb
  rw [Finset.mem_inter] at ha hb
  by_contra hne
  have hmLines : m ∈ lines := by
    rw [← List.mem_toFinset, hset]
    exact hm
  subst lines
  rw [List.mem_map] at hmLines
  rcases hmLines with ⟨lv, hlv, hmline⟩
  have huM : a ∈ laneLine lv lane := by
    rw [hmline]
    exact ha.2
  have hvM : b ∈ laneLine lv lane := by
    rw [hmline]
    exact hb.2
  have hconf : conflictVal rows a.val b.val lane = true :=
    (conflictVal_iff_exists_laneLine rows a b lane).mpr ⟨lv, hlv, huM, hvM⟩
  have hca : laneBit (cv.getD a.val 0) lane = true := (mem_laneLine cv lane a).mp ha.1
  have hcb : laneBit (cv.getD b.val 0) lane = true := (mem_laneLine cv lane b).mp hb.1
  have hpair : (a.val,b.val) ∈ pairListAll13 ∨ (b.val,a.val) ∈ pairListAll13 := by
    unfold pairListAll13
    by_cases hab : a.val < b.val
    · left
      exact BitplaneFamilyValidity.mem_rowIndexPairs.mpr ⟨a.isLt, hab, b.isLt⟩
    · right
      have hba : b.val < a.val := by
        have hneval : a.val ≠ b.val := by
          intro h
          exact hne (Fin.ext h)
        omega
      exact BitplaneFamilyValidity.mem_rowIndexPairs.mpr ⟨b.isLt, hba, a.isLt⟩
  have hot (u v : Fin 13)
      (hcu : laneBit (cv.getD u.val 0) lane = true)
      (hcv : laneBit (cv.getD v.val 0) lane = true)
      (hc : conflictVal rows u.val v.val lane = true) :
      laneBit ((cv.getD u.val 0) &&& (cv.getD v.val 0) &&&
        conflictPlane rows u.val v.val) lane = true := by
    rw [laneBit_land, laneBit_land]
    rw [hcu, hcv]
    simp
    rw [laneBit_conflictPlane]
    exact hc
  rcases hpair with hp | hp
  · have hbit := hot a b hca hcb hconf
    have hany : ((pairListAll13.map fun p =>
        (cv.getD p.1 0) &&& (cv.getD p.2 0) &&& conflictPlane rows p.1 p.2).any
        fun x => laneBit x lane) = true := by
      apply List.any_eq_true.mpr
      exact ⟨_, List.mem_map.mpr ⟨(a.val,b.val), hp, rfl⟩, hbit⟩
    have hz := laneBit_false_of_foldOr_any_false _ lane hlegal
    rw [hany] at hz
    cases hz
  · have hbit := hot b a hcb hca (by
      have hs := (conflictVal_iff_exists_laneLine rows b a lane).mpr ⟨lv, hlv, hvM, huM⟩
      exact hs)
    have hany : ((pairListAll13.map fun p =>
        (cv.getD p.1 0) &&& (cv.getD p.2 0) &&& conflictPlane rows p.1 p.2).any
        fun x => laneBit x lane) = true := by
      apply List.any_eq_true.mpr
      exact ⟨_, List.mem_map.mpr ⟨(b.val,a.val), hp, rfl⟩, hbit⟩
    have hz := laneBit_false_of_foldOr_any_false _ lane hlegal
    rw [hany] at hz
    cases hz


/-- Completeness direction for candidate-aware legality: mathematical pair legality
implies that the generated illegality plane is clear. -/
theorem illegalVarPlane_false_of_pairLegal
    (rows : List (List Nat)) (cv : List Nat) (lane : Nat)
    (lines : List (Finset (Fin 13))) (Fset : Finset (Finset (Fin 13)))
    (hlines : lines = rows.map fun lv => laneLine lv lane)
    (hset : lines.toFinset = Fset)
    (hpairLegal : ∀ m ∈ Fset, ((laneLine cv lane) ∩ m).card ≤ 1) :
    laneBit (illegalVarPlane rows cv) lane = false := by
  cases hb : laneBit (illegalVarPlane rows cv) lane
  · rfl
  · exfalso
    unfold illegalVarPlane at hb
    rw [laneBit_foldOr] at hb
    rcases List.any_eq_true.mp hb with ⟨bp, hbp, hbit⟩
    rcases List.mem_map.mp hbp with ⟨p, hp, rfl⟩
    rcases p with ⟨u, v⟩
    have hp12 : u < 13 ∧ u < v ∧ v < 13 := by
      have hp0 : (u,v) ∈ pairListAll13 := hp
      unfold pairListAll13 at hp0
      exact mem_rowIndexPairs.mp hp0
    let uu : Fin 13 := ⟨u, hp12.1⟩
    let vv : Fin 13 := ⟨v, hp12.2.2⟩
    rw [laneBit_land, laneBit_land, Bool.and_eq_true, Bool.and_eq_true] at hbit
    rcases hbit with ⟨⟨hcu, hcv⟩, hconf⟩
    have hconfsem := (conflictVal_iff_exists_laneLine rows uu vv lane).mp (by
      rwa [laneBit_conflictPlane] at hconf)
    rcases hconfsem with ⟨lv, hlv, huM, hvM⟩
    subst lines
    let m := laneLine lv lane
    have hmLines : m ∈ (rows.map fun lv2 => laneLine lv2 lane) := by
      exact List.mem_map.mpr ⟨lv, hlv, rfl⟩
    have hmF : m ∈ Fset := by
      rw [← hset]
      exact List.mem_toFinset.mpr hmLines
    have huX : uu ∈ laneLine cv lane := (mem_laneLine cv lane uu).mpr hcu
    have hvX : vv ∈ laneLine cv lane := (mem_laneLine cv lane vv).mpr hcv
    have huI : uu ∈ (laneLine cv lane) ∩ m := Finset.mem_inter.mpr ⟨huX, huM⟩
    have hvI : vv ∈ (laneLine cv lane) ∩ m := Finset.mem_inter.mpr ⟨hvX, hvM⟩
    have hle := hpairLegal m hmF
    have heq := (Finset.card_le_one.mp hle) uu huI vv hvI
    have hne : uu ≠ vv := by
      intro h
      have : u = v := congrArg Fin.val h
      omega
    exact hne heq

#print axioms BitplaneScanVarLegality.illegalVarPlane_false_of_pairLegal

#print axioms BitplaneScanVarLegality.pairLegal_of_illegalVarPlane_lane_false

end BitplaneScanVarLegality
