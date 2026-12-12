import BitplaneLaneGeometry

namespace BitplaneLegalityBridge

open BitplaneLaneGeometry BitplaneScanLogic BitplaneCount4 SizeInterMaximality

/-- Conflict planes reflect exactly the existence of a represented lane line containing
both vertices. -/
theorem conflictVal_iff_exists_laneLine
    (lineVertexPlanes : List (List Nat)) (u v : Fin 13) (lane : Nat) :
    conflictVal lineVertexPlanes u.val v.val lane = true ↔
      ∃ lv ∈ lineVertexPlanes, u ∈ laneLine lv lane ∧ v ∈ laneLine lv lane := by
  unfold conflictVal
  constructor
  · intro h
    rcases List.any_eq_true.mp h with ⟨lv, hlv, hboth⟩
    rw [Bool.and_eq_true] at hboth
    exact ⟨lv, hlv, (mem_laneLine lv lane u).mpr hboth.1, (mem_laneLine lv lane v).mpr hboth.2⟩
  · intro h
    rcases h with ⟨lv, hlv, hu, hv⟩
    apply List.any_eq_true.mpr
    refine ⟨lv, hlv, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨(mem_laneLine lv lane u).mp hu, (mem_laneLine lv lane v).mp hv⟩

/-- Specification of the unordered candidate-pair list used by the generated scan. -/
def PairListComplete (pairs : List (Nat × Nat)) (x : Finset (Fin 13)) : Prop :=
  ∀ u v : Fin 13, u ∈ x → v ∈ x → u ≠ v →
    (u.val, v.val) ∈ pairs ∨ (v.val, u.val) ∈ pairs

/-- If every candidate pair is represented and the illegality OR is false, no existing
line can share two vertices with the candidate.  This is exactly pair legality. -/
theorem pairLegal_of_illegalVal_false
    (lineVertexPlanes : List (List Nat)) (pairs : List (Nat × Nat)) (lane : Nat)
    (lines : List (Finset (Fin 13))) (Fset : Finset (Finset (Fin 13))) (x : Finset (Fin 13))
    (hlines : lines = lineVertexPlanes.map fun lv => laneLine lv lane)
    (hset : lines.toFinset = Fset)
    (hpairs : PairListComplete pairs x)
    (hillegal : illegalVal lineVertexPlanes pairs lane = false) :
    ∀ m ∈ Fset, (x ∩ m).card ≤ 1 := by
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
  have huX : a ∈ x := ha.1
  have hvX : b ∈ x := hb.1
  have huM : a ∈ laneLine lv lane := by
    rw [hmline]
    exact ha.2
  have hvM : b ∈ laneLine lv lane := by
    rw [hmline]
    exact hb.2
  have hp := hpairs a b huX hvX hne
  rcases hp with hpab | hpba
  · have hconf : conflictVal lineVertexPlanes a.val b.val lane = true :=
      (conflictVal_iff_exists_laneLine lineVertexPlanes a b lane).mpr ⟨lv, hlv, huM, hvM⟩
    have hil : illegalVal lineVertexPlanes pairs lane = true := by
      unfold illegalVal
      exact List.any_eq_true.mpr ⟨(a.val, b.val), hpab, hconf⟩
    rw [hillegal] at hil
    cases hil
  · have hconf : conflictVal lineVertexPlanes b.val a.val lane = true :=
      (conflictVal_iff_exists_laneLine lineVertexPlanes b a lane).mpr ⟨lv, hlv, hvM, huM⟩
    have hil : illegalVal lineVertexPlanes pairs lane = true := by
      unfold illegalVal
      exact List.any_eq_true.mpr ⟨(b.val, a.val), hpba, hconf⟩
    rw [hillegal] at hil
    cases hil

/-- Soundness of the generated candidate-pair list: every listed pair really consists
of two distinct candidate vertices.  This is the direction needed for scan completeness. -/
def PairListSound (pairs : List (Nat × Nat)) (x : Finset (Fin 13)) : Prop :=
  ∀ u v : Nat, (u, v) ∈ pairs →
    ∃ hu : u < 13, ∃ hv : v < 13,
      (⟨u, hu⟩ : Fin 13) ∈ x ∧ (⟨v, hv⟩ : Fin 13) ∈ x ∧ u ≠ v

/-- Completeness direction for legality: if every existing line is pair-disjoint from
the candidate, the illegality OR must be false. -/
theorem illegalVal_false_of_pairLegal
    (lineVertexPlanes : List (List Nat)) (pairs : List (Nat × Nat)) (lane : Nat)
    (lines : List (Finset (Fin 13))) (Fset : Finset (Finset (Fin 13))) (x : Finset (Fin 13))
    (hlines : lines = lineVertexPlanes.map fun lv => laneLine lv lane)
    (hset : lines.toFinset = Fset)
    (hpairs : PairListSound pairs x)
    (hpairLegal : ∀ m ∈ Fset, (x ∩ m).card ≤ 1) :
    illegalVal lineVertexPlanes pairs lane = false := by
  cases hil : illegalVal lineVertexPlanes pairs lane
  · rfl
  · exfalso
    unfold illegalVal at hil
    rcases List.any_eq_true.mp hil with ⟨p, hp, hconf⟩
    rcases p with ⟨u, v⟩
    rcases hpairs u v hp with ⟨hu, hv, huX, hvX, huv⟩
    let uu : Fin 13 := ⟨u, hu⟩
    let vv : Fin 13 := ⟨v, hv⟩
    have hconf' : conflictVal lineVertexPlanes u v lane = true := hconf
    have huvv : uu ≠ vv := by
      intro h
      exact huv (Fin.ext_iff.mp h)
    have hex := (conflictVal_iff_exists_laneLine lineVertexPlanes uu vv lane).mp hconf'
    rcases hex with ⟨lv, hlv, huM, hvM⟩
    subst lines
    let m := laneLine lv lane
    have hmLines : m ∈ (lineVertexPlanes.map fun lv2 => laneLine lv2 lane) := by
      exact List.mem_map.mpr ⟨lv, hlv, rfl⟩
    have hmF : m ∈ Fset := by
      rw [← hset]
      exact List.mem_toFinset.mpr hmLines
    have hcard := hpairLegal m hmF
    have huI : uu ∈ x ∩ m := Finset.mem_inter.mpr ⟨huX, huM⟩
    have hvI : vv ∈ x ∩ m := Finset.mem_inter.mpr ⟨hvX, hvM⟩
    have heq := (Finset.card_le_one.mp hcard) uu huI vv hvI
    exact huvv heq

#print axioms illegalVal_false_of_pairLegal

#print axioms conflictVal_iff_exists_laneLine
#print axioms pairLegal_of_illegalVal_false

end BitplaneLegalityBridge
