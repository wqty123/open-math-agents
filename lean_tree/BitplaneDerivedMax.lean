import BitplaneUniformScanBridge
import BitplaneEraseIdxBridge

namespace BitplaneDerivedMax

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic

/-- Lane-wise mux on 4-bit vectors: lanes with `sel` one choose `a`, lanes with zero choose `b`. -/
def select4 (full sel : Nat) (a b : Vec4) : Vec4 :=
  let n := bn full sel
  ⟨(sel &&& a.b0) ||| (n &&& b.b0),
   (sel &&& a.b1) ||| (n &&& b.b1),
   (sel &&& a.b2) ||| (n &&& b.b2),
   (sel &&& a.b3) ||| (n &&& b.b3)⟩

theorem val4_select4 {full sel lane : Nat} (a b : Vec4)
    (hf : laneBit full lane = true) :
    val4 (select4 full sel a b) lane =
      (if laneBit sel lane then val4 a lane else val4 b lane) := by
  simp [select4, val4, laneBit_land, laneBit_lor, laneBit_bn hf]
  cases hs : laneBit sel lane <;>
  cases a0 : laneBit a.b0 lane <;>
  cases a1 : laneBit a.b1 lane <;>
  cases a2 : laneBit a.b2 lane <;>
  cases a3 : laneBit a.b3 lane <;>
  cases b0 : laneBit b.b0 lane <;>
  cases b1 : laneBit b.b1 lane <;>
  cases b2 : laneBit b.b2 lane <;>
  cases b3 : laneBit b.b3 lane <;> simp [bval]

/-- Lane-wise maximum of two packed 4-bit vectors. -/
def max4 (full : Nat) (a b : Vec4) : Vec4 :=
  select4 full (gt4 full a b) a b

theorem val4_max4 {width lane : Nat} (hl : lane < width) (a b : Vec4) :
    val4 (max4 (fullMask width) a b) lane =
      max (val4 a lane) (val4 b lane) := by
  unfold max4
  rw [val4_select4 _ _ (laneBit_fullMask hl), gt4_correct hl]
  by_cases h : val4 a lane > val4 b lane
  · simp [h, max_eq_left (Nat.le_of_lt h)]
  · have hb : val4 b lane ≥ val4 a lane := by omega
    simp [h, max_eq_right hb]

/-- Folded lane-wise maximum of a list of packed 4-bit vectors. -/
def max4List (full : Nat) : List Vec4 → Vec4
  | [] => zero4
  | x :: xs => max4 full x (max4List full xs)

/-- Semantic lane-wise maximum of a list of packed vectors. -/
def maxValList : List Vec4 → Nat → Nat
  | [], _ => 0
  | x :: xs, lane => max (val4 x lane) (maxValList xs lane)

theorem val4_max4List {width lane : Nat} (hl : lane < width) : ∀ xs : List Vec4,
    val4 (max4List (fullMask width) xs) lane = maxValList xs lane
  | [] => by
      simp [max4List, maxValList, val4_zero4]
  | x :: xs => by
      simp [max4List, maxValList, val4_max4 hl, val4_max4List hl xs]

theorem le_maxValList_of_mem (xs : List Vec4) (x : Vec4) (lane : Nat)
    (h : x ∈ xs) : val4 x lane ≤ maxValList xs lane := by
  induction xs generalizing x with
  | nil => cases h
  | cons z zs ih =>
      rcases List.mem_cons.mp h with rfl | htail
      · change val4 x lane ≤ max (val4 x lane) (maxValList zs lane)
        exact Nat.le_max_left _ _
      · have hz := ih x htail
        change val4 x lane ≤ max (val4 z lane) (maxValList zs lane)
        exact le_trans hz (Nat.le_max_right _ _)

theorem exists_eq_maxValList_of_mem (xs : List Vec4) (lane : Nat)
    (hne : xs ≠ []) : ∃ x ∈ xs, val4 x lane = maxValList xs lane := by
  induction xs with
  | nil => contradiction
  | cons z zs ih =>
      by_cases hzs : zs = []
      · subst hzs
        exact ⟨z, by simp, by simp [maxValList]⟩
      · rcases ih hzs with ⟨y, hy, hym⟩
        by_cases hxy : val4 z lane ≥ maxValList zs lane
        · refine ⟨z, by simp, ?_⟩
          change val4 z lane = max (val4 z lane) (maxValList zs lane)
          exact (max_eq_left hxy).symm
        · have hyx : maxValList zs lane > val4 z lane := by omega
          refine ⟨y, by simp [hy], ?_⟩
          change val4 y lane = max (val4 z lane) (maxValList zs lane)
          exact hym.trans (max_eq_right (Nat.le_of_lt hyx)).symm

/-- The derived bitwise maximum is a valid per-line maximum witness for every member vector. -/
theorem maxLineConsistent_derived {width lane : Nat} (hl : lane < width)
    (bcs : List Vec4) {bc : Vec4} (hbc : bc ∈ bcs) :
    maxLineConsistent bc (max4List (fullMask width) bcs)
      (eq4 (fullMask width) bc (max4List (fullMask width) bcs)) lane := by
  constructor
  · rw [val4_max4List hl]
    exact le_maxValList_of_mem bcs bc lane hbc
  · rw [eq4_correct hl]
    constructor
    · intro hbit
      exact of_decide_eq_true hbit
    · intro heq
      simp [heq]

#print axioms val4_select4
#print axioms val4_max4
#print axioms val4_max4List
#print axioms maxLineConsistent_derived

end BitplaneDerivedMax
