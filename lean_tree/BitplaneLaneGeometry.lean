import BitplaneScanLogic
import SizeInterMaximality
import SizeInterListModel
import Mathlib.Data.Fintype.Basic

namespace BitplaneLaneGeometry

open BitplaneScanLogic BitplaneCount4 SizeInterMaximality

/-- The line represented by one row of vertex planes at one bit lane. -/
def laneLine (lv : List Nat) (lane : Nat) : Finset (Fin 13) :=
  Finset.univ.filter (fun v => laneBit (lv.getD v.val 0) lane = true)

theorem mem_laneLine (lv : List Nat) (lane : Nat) (v : Fin 13) :
    v ∈ laneLine lv lane ↔ laneBit (lv.getD v.val 0) lane = true := by
  simp [laneLine]

/-- Vertex indices of a finset, in the exact format used by generated candidate lists. -/
noncomputable def vertValList (x : Finset (Fin 13)) : List Nat :=
  x.toList.map Fin.val

/-- Lane-level OR over candidate vertex planes is exactly geometric intersection with the
lane's line, when the candidate list is the vertex list of `x`. -/
theorem icValFor_vertValList_eq_intersects
    (lv : List Nat) (lane : Nat) (x : Finset (Fin 13)) :
    icValFor lv (vertValList x) lane = true ↔ Intersects (laneLine lv lane) x := by
  unfold icValFor vertValList Intersects
  constructor
  · intro h
    rcases List.any_eq_true.mp h with ⟨v, hv, hbit⟩
    rw [List.mem_map] at hv
    rcases hv with ⟨a, ha, hva⟩
    have haL : a ∈ laneLine lv lane := by
      rw [mem_laneLine]
      subst hva
      exact hbit
    exact ⟨a, Finset.mem_inter.mpr ⟨haL, Finset.mem_toList.mp ha⟩⟩
  · intro h
    rcases h with ⟨a, ha⟩
    rw [Finset.mem_inter] at ha
    apply List.any_eq_true.mpr
    refine ⟨a.val, ?_, ?_⟩
    · rw [List.mem_map]
      exact ⟨a, Finset.mem_toList.mpr ha.2, rfl⟩
    · exact (mem_laneLine lv lane a).mp ha.1

open SizeInterListModel

def intersectsCountList (lines : List (Finset (Fin 13))) (x : Finset (Fin 13)) : Nat :=
  (lines.map fun m => if Intersects m x then 1 else 0).sum

/-- The bitplane count of candidate-intersection planes is exactly the number of lane
lines intersecting `x`. -/
theorem countBoolVal_icVals_eq_intersectsCount
    (lineVertexPlanes : List (List Nat)) (lane : Nat) (x : Finset (Fin 13)) :
    countBoolVal (icVals lineVertexPlanes (vertValList x) lane) =
      intersectsCountList (lineVertexPlanes.map fun lv => laneLine lv lane) x := by
  induction lineVertexPlanes with
  | nil => rfl
  | cons lv lvs ih =>
      change bval (icValFor lv (vertValList x) lane) +
          countBoolVal (icVals lvs (vertValList x) lane) =
        (if Intersects (laneLine lv lane) x then 1 else 0) +
          intersectsCountList (lvs.map fun lv => laneLine lv lane) x
      rw [ih]
      have hh := icValFor_vertValList_eq_intersects lv lane x
      by_cases hix : Intersects (laneLine lv lane) x
      · have hb : icValFor lv (vertValList x) lane = true := hh.mpr hix
        simp [hb, hix]
        rfl
      · have hb : icValFor lv (vertValList x) lane = false := by
          cases hbv : icValFor lv (vertValList x) lane
          · rfl
          · exact False.elim (hix (hh.mp hbv))
        simp [hb, hix]
        rfl

theorem intersectsCount_eq_interCountList_of_notMem
    (lines : List (Finset (Fin 13))) (x : Finset (Fin 13)) (hx : x ∉ lines) :
    intersectsCountList lines x = interCountList lines x := by
  induction lines with
  | nil => rfl
  | cons m ms ih =>
      have hxm : x ≠ m := by
        intro h
        exact hx (by simp [h])
      have hxms : x ∉ ms := by
        intro h
        exact hx (by simp [h])
      change (if Intersects m x then 1 else 0) + intersectsCountList ms x =
        (if m ≠ x ∧ Intersects m x then 1 else 0) + interCountList ms x
      rw [ih hxms]
      have hmx : m ≠ x := fun h => hxm h.symm
      by_cases hix : Intersects m x
      · simp [hix, hmx]
      · simp [hix, hmx]

theorem zip_map_same {α β γ} (f : α → β) (g : α → γ) : ∀ l : List α,
    (l.map f).zip (l.map g) = l.map (fun x => (f x, g x))
  | [] => rfl
  | x :: xs => by simp [zip_map_same f g xs]

theorem any_zip_map_same {α} (f : α → Nat) (g : α → Nat) (p : Nat → Nat → Bool) :
    ∀ l : List α,
    (((l.map f).zip (l.map g)).any fun q => p q.1 q.2) =
      l.any (fun x => p (f x) (g x)) := by
  intro l
  rw [zip_map_same, List.any_map]
  rfl

/-- If argmax planes are aligned line-by-line with the input planes, `hitMaxVal` is simply
the row-list existential “this line intersects the candidate and is marked argmax”. -/

theorem any_zip_map_same_pair {α β γ} (f : α → β) (g : α → γ) (p : β × γ → Bool) :
    ∀ l : List α,
    (((l.map f).zip (l.map g)).any p) =
      l.any (fun x => p (f x, g x)) := by
  intro l
  rw [zip_map_same, List.any_map]
  rfl

theorem hitMaxVal_aligned (lineVertexPlanes : List (List Nat)) (cand : List Nat)
    (amOf : List Nat → Nat) (lane : Nat) :
    hitMaxVal (icPlanes' lineVertexPlanes cand)
        (lineVertexPlanes.map amOf) lane =
      lineVertexPlanes.any (fun lv =>
        icValFor lv cand lane && laneBit (amOf lv) lane) := by
  unfold hitMaxVal icPlanes'
  rw [any_zip_map_same_pair]
  apply List.any_congr rfl
  intro lv
  rw [laneBit_icPlaneFor]

/-- Semantic interpretation of aligned hit planes: a hit is exactly a line that both
intersects the candidate and satisfies the per-line argmax predicate. -/
theorem hitMaxVal_aligned_iff_exists
    (lineVertexPlanes : List (List Nat)) (lane : Nat) (x : Finset (Fin 13))
    (amOf : List Nat → Nat) (P : List Nat → Prop)
    (ham : ∀ lv ∈ lineVertexPlanes,
      (laneBit (amOf lv) lane = true) ↔ P lv) :
    hitMaxVal (icPlanes' lineVertexPlanes (vertValList x))
        (lineVertexPlanes.map amOf) lane = true ↔
      ∃ lv ∈ lineVertexPlanes, Intersects (laneLine lv lane) x ∧ P lv := by
  rw [hitMaxVal_aligned]
  constructor
  · intro h
    rcases List.any_eq_true.mp h with ⟨lv, hlv, hboth⟩
    rw [Bool.and_eq_true] at hboth
    rcases hboth with ⟨hic, hambit⟩
    exact ⟨lv, hlv,
      (icValFor_vertValList_eq_intersects lv lane x).mp hic,
      (ham lv hlv).mp hambit⟩
  · intro h
    rcases h with ⟨lv, hlv, hinter, hp⟩
    apply List.any_eq_true.mpr
    refine ⟨lv, hlv, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨(icValFor_vertValList_eq_intersects lv lane x).mpr hinter,
      (ham lv hlv).mpr hp⟩

theorem exists_laneLine_mem_iff_fin
    (lineVertexPlanes : List (List Nat)) (lane : Nat) (P : Finset (Fin 13) → Prop) :
    (∃ lv ∈ lineVertexPlanes, P (laneLine lv lane)) ↔
      ∃ i : Fin (lineVertexPlanes.map fun lv => laneLine lv lane).length,
        P ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) := by
  constructor
  · intro h
    rcases h with ⟨lv, hlv, hp⟩
    rcases List.mem_iff_getElem.mp hlv with ⟨i, hi, rfl⟩
    have himap : i < (lineVertexPlanes.map fun lv => laneLine lv lane).length := by
      simpa using hi
    refine ⟨⟨i, himap⟩, ?_⟩
    have hm : ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]'himap) =
        laneLine lineVertexPlanes[i] lane := List.getElem_map _
    change P ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]'himap)
    rw [hm]
    exact hp
  · intro h
    rcases h with ⟨i, hp⟩
    have hi : i.val < lineVertexPlanes.length := by
      simpa using i.isLt
    refine ⟨lineVertexPlanes[i.val], List.getElem_mem hi, ?_⟩
    have hm : ((lineVertexPlanes.map fun lv => laneLine lv lane)[i]) =
        laneLine lineVertexPlanes[i.val] lane := List.getElem_map _
    rwa [hm] at hp

#print axioms exists_laneLine_mem_iff_fin

#print axioms hitMaxVal_aligned_iff_exists

#print axioms hitMaxVal_aligned


theorem intersects_symm (a b : Finset (Fin 13)) :
    Intersects a b ↔ Intersects b a := by
  constructor
  · intro h
    rcases h with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hx.2, hx.1⟩⟩
  · intro h
    rcases h with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hx.2, hx.1⟩⟩

/-- Pairwise intersection bitplanes over all 13 vertices reflect exact geometric
intersection of the two lane lines. -/
theorem lineInterVal_range13_eq_intersects
    (lv1 lv2 : List Nat) (lane : Nat) :
    lineInterVal lv1 lv2 (List.range 13) lane = true ↔
      Intersects (laneLine lv1 lane) (laneLine lv2 lane) := by
  unfold lineInterVal Intersects
  constructor
  · intro h
    rcases List.any_eq_true.mp h with ⟨v, hv, hboth⟩
    rw [Bool.and_eq_true] at hboth
    rcases hboth with ⟨hb1, hb2⟩
    have hvlt : v < 13 := List.mem_range.mp hv
    let a : Fin 13 := ⟨v, hvlt⟩
    have ha1 : a ∈ laneLine lv1 lane := by
      rw [mem_laneLine]
      exact hb1
    have ha2 : a ∈ laneLine lv2 lane := by
      rw [mem_laneLine]
      exact hb2
    exact ⟨a, Finset.mem_inter.mpr ⟨ha1, ha2⟩⟩
  · intro h
    rcases h with ⟨a, ha⟩
    rw [Finset.mem_inter] at ha
    apply List.any_eq_true.mpr
    refine ⟨a.val, List.mem_range.mpr a.isLt, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨(mem_laneLine lv1 lane a).mp ha.1, (mem_laneLine lv2 lane a).mp ha.2⟩

def interPlanesFor (lineVertexPlanes : List (List Nat)) (lv : List Nat) : List Nat :=
  lineVertexPlanes.map fun lv2 => lineInterPlane lv lv2 (List.range 13)

/-- The bitplane count of pairwise intersection planes is exactly the number of lane
lines intersecting the selected lane line (including the selected line itself). -/
theorem countVal_interPlanesFor_eq_intersectsCount
    (lineVertexPlanes : List (List Nat)) (lv : List Nat) (lane : Nat) :
    countVal (interPlanesFor lineVertexPlanes lv) lane =
      intersectsCountList (lineVertexPlanes.map fun lv2 => laneLine lv2 lane)
        (laneLine lv lane) := by
  induction lineVertexPlanes with
  | nil => rfl
  | cons lv2 lvs ih =>
      change bval (laneBit (lineInterPlane lv lv2 (List.range 13)) lane) +
          countVal (interPlanesFor lvs lv) lane =
        (if Intersects (laneLine lv2 lane) (laneLine lv lane) then 1 else 0) +
          intersectsCountList (lvs.map fun lv3 => laneLine lv3 lane) (laneLine lv lane)
      rw [ih]
      have hb := laneBit_lineInterPlane lv lv2 (List.range 13) lane
      have hh := lineInterVal_range13_eq_intersects lv lv2 lane
      by_cases hix : Intersects (laneLine lv2 lane) (laneLine lv lane)
      · have hv : lineInterVal lv lv2 (List.range 13) lane = true := hh.mpr ((intersects_symm _ _).mpr hix)
        have hp : laneBit (lineInterPlane lv lv2 (List.range 13)) lane = true := by
          rw [hb]
          exact hv
        simp [hp, hix]
        rfl
      · have hv : lineInterVal lv lv2 (List.range 13) lane = false := by
          cases hv0 : lineInterVal lv lv2 (List.range 13) lane
          · rfl
          · exact False.elim (hix ((intersects_symm _ _).mp (hh.mp hv0)))
        have hp : laneBit (lineInterPlane lv lv2 (List.range 13)) lane = false := by
          rw [hb]
          exact hv
        simp [hp, hix]
        rfl

#print axioms countVal_interPlanesFor_eq_intersectsCount

#print axioms lineInterVal_range13_eq_intersects

#print axioms countBoolVal_icVals_eq_intersectsCount
/-- `intersectsCountList` counts the target line itself, while `interCountList` excludes it.
For a nodup line list their difference is exactly the self-intersection indicator. -/
theorem intersectsCountList_eq_interCountList_add_self
    (lines : List (Finset (Fin 13))) (L : Finset (Fin 13))
    (hmem : L ∈ lines) (hnd : lines.Nodup) :
    intersectsCountList lines L =
      interCountList lines L + (if Intersects L L then 1 else 0) := by
  induction lines with
  | nil => cases hmem
  | cons m ms ih =>
      have hndm : m ∉ ms := (List.nodup_cons.mp hnd).1
      have hndms : ms.Nodup := (List.nodup_cons.mp hnd).2
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hlms
      ·
        have hnot : L ∉ ms := hndm
        have htail := intersectsCount_eq_interCountList_of_notMem ms L hnot
        change (if Intersects L L then 1 else 0) + intersectsCountList ms L =
          ((if L ≠ L ∧ Intersects L L then 1 else 0) + interCountList ms L) +
            (if Intersects L L then 1 else 0)
        rw [htail]
        simp
        omega
      · have hne : m ≠ L := by
          intro h
          exact hndm (h.symm ▸ hlms)
        have hrec := ih hlms hndms
        change (if Intersects m L then 1 else 0) + intersectsCountList ms L =
          ((if m ≠ L ∧ Intersects m L then 1 else 0) + interCountList ms L) +
            (if Intersects L L then 1 else 0)
        have hhead : (if m ≠ L ∧ Intersects m L then 1 else 0) =
            (if Intersects m L then 1 else 0) := by
          simp [hne]
        rw [hhead, hrec]
        omega

/-- Removing the unique target line turns inclusive intersection counting into exactly
`interCountList`. -/
theorem intersectsCount_erase_eq_interCountList
    (lines : List (Finset (Fin 13))) (L : Finset (Fin 13))
    (hmem : L ∈ lines) (hnd : lines.Nodup) :
    intersectsCountList (lines.erase L) L = interCountList lines L := by
  induction lines with
  | nil => cases hmem
  | cons m ms ih =>
      have hndm : m ∉ ms := (List.nodup_cons.mp hnd).1
      have hndms : ms.Nodup := (List.nodup_cons.mp hnd).2
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hlms
      · have hnot : L ∉ ms := hndm
        have htail := intersectsCount_eq_interCountList_of_notMem ms L hnot
        simp [List.erase_cons_head, htail]
        change interCountList ms L =
          (if L ≠ L ∧ Intersects L L then 1 else 0) + interCountList ms L
        simp
      · have hne : m ≠ L := by
          intro h
          exact hndm (h.symm ▸ hlms)
        have hrec := ih hlms hndms
        have hhead : (if m ≠ L ∧ Intersects m L then 1 else 0) =
            (if Intersects m L then 1 else 0) := by
          simp [hne]
        simp [List.erase_cons_tail, hne]
        change (if Intersects m L then 1 else 0) + intersectsCountList (ms.erase L) L =
          (if m ≠ L ∧ Intersects m L then 1 else 0) + interCountList ms L
        rw [hrec, hhead]

def interPlanesExcludingIdx (lineVertexPlanes : List (List Nat))
    (i : Fin lineVertexPlanes.length) : List Nat :=
  (lineVertexPlanes.eraseIdx i.val).map fun lv2 =>
    lineInterPlane (lineVertexPlanes[i]) lv2 (List.range 13)

#print axioms intersectsCount_erase_eq_interCountList

#print axioms intersectsCountList_eq_interCountList_add_self

#print axioms intersectsCount_eq_interCountList_of_notMem

#print axioms icValFor_vertValList_eq_intersects

end BitplaneLaneGeometry
