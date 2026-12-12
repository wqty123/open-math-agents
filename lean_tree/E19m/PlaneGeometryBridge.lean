import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Card

namespace E19PlaneGeometry

def planeSet (planes : Fin 13 → Nat) (lane : Nat) : Finset (Fin 13) :=
  Finset.univ.filter (fun x => (planes x).testBit lane)

theorem mem_planeSet (planes : Fin 13 → Nat) (lane : Nat) (x : Fin 13) :
    x ∈ planeSet planes lane ↔ (planes x).testBit lane = true := by
  simp [planeSet]

def foldOr (xs : List α) (f : α → Nat) : Nat :=
  xs.foldl (fun acc x => Nat.lor acc (f x)) 0

theorem testBit_foldl_or (xs : List α) (f : α → Nat) (init lane : Nat) :
    (xs.foldl (fun acc x => Nat.lor acc (f x)) init).testBit lane =
      (init.testBit lane || xs.any (fun x => (f x).testBit lane)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      rw [List.foldl_cons, ih]
      change ((init ||| f x).testBit lane || xs.any fun y => (f y).testBit lane) =
        (init.testBit lane || (x :: xs).any fun y => (f y).testBit lane)
      rw [Nat.testBit_lor]
      simp [List.any_cons, Bool.or_assoc]

theorem testBit_foldOr (xs : List α) (f : α → Nat) (lane : Nat) :
    (foldOr xs f).testBit lane = xs.any (fun x => (f x).testBit lane) := by
  unfold foldOr
  rw [testBit_foldl_or]
  simp

def vertices13 : List (Fin 13) := List.finRange 13

def pairBits (line cand : Fin 13 → Nat) (x z : Fin 13) : Nat :=
  Nat.land (Nat.land (line x) (cand x)) (Nat.land (line z) (cand z))

theorem pairBits_correct (line cand : Fin 13 → Nat) (x z : Fin 13) (lane : Nat) :
    (pairBits line cand x z).testBit lane = true ↔
      (line x).testBit lane = true ∧ (cand x).testBit lane = true ∧
      (line z).testBit lane = true ∧ (cand z).testBit lane = true := by
  unfold pairBits
  change ((((line x &&& cand x) &&& (line z &&& cand z)).testBit lane) = true) ↔ _
  rw [Nat.testBit_land, Nat.testBit_land, Nat.testBit_land]
  constructor
  · intro h
    have h1 := Bool.and_eq_true_iff.mp h
    have h2 := Bool.and_eq_true_iff.mp h1.1
    have h3 := Bool.and_eq_true_iff.mp h1.2
    exact ⟨h2.1,h2.2,h3.1,h3.2⟩
  · intro h
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h.1,h.2.1⟩,
      Bool.and_eq_true_iff.mpr ⟨h.2.2.1,h.2.2.2⟩⟩


def constPlanes (ones : Nat) (B : Finset (Fin 13)) : Fin 13 → Nat :=
  fun x => if x ∈ B then ones else 0

theorem planeSet_const (ones : Nat) (B : Finset (Fin 13)) (lane : Nat)
    (hones : ones.testBit lane = true) :
    planeSet (constPlanes ones B) lane = B := by
  ext x
  by_cases hx : x ∈ B
  · rw [mem_planeSet]
    simp [constPlanes, hx, hones]
  · rw [mem_planeSet]
    simp [constPlanes, hx]

/-- Plane whose lane bit is true exactly when the two represented vertex sets intersect. -/
def hitPlane (line cand : Fin 13 → Nat) : Nat :=
  foldOr vertices13 (fun x => Nat.land (line x) (cand x))

theorem hitPlane_correct (line cand : Fin 13 → Nat) (lane : Nat) :
    (hitPlane line cand).testBit lane = true ↔
      (planeSet line lane ∩ planeSet cand lane).Nonempty := by
  unfold hitPlane
  rw [testBit_foldOr, List.any_eq_true]
  constructor
  · rintro ⟨x, _hx, hb⟩
    refine ⟨x, ?_⟩
    rw [Finset.mem_inter, mem_planeSet, mem_planeSet]
    have hb' : ((line x).testBit lane && (cand x).testBit lane) = true := by
      simpa [Nat.testBit_land] using hb
    exact Bool.and_eq_true_iff.mp hb'
  · rintro ⟨x, hx⟩
    refine ⟨x, List.mem_finRange x, ?_⟩
    rw [Finset.mem_inter, mem_planeSet, mem_planeSet] at hx
    change ((line x &&& cand x).testBit lane) = true
    rw [Nat.testBit_land]
    exact Bool.and_eq_true_iff.mpr hx

/-- Plane detecting two distinct shared vertices in unordered pairs. -/
def conflictPlane (line cand : Fin 13 → Nat) : Nat :=
  foldOr vertices13 (fun x =>
    foldOr vertices13 (fun z => if x < z then pairBits line cand x z else 0))

theorem conflictInner_correct (line cand : Fin 13 → Nat) (x : Fin 13) (lane : Nat) :
    (foldOr vertices13 (fun z => if x < z then pairBits line cand x z else 0)).testBit lane = true ↔
      ∃ z : Fin 13, x < z ∧
        (line x).testBit lane = true ∧ (cand x).testBit lane = true ∧
        (line z).testBit lane = true ∧ (cand z).testBit lane = true := by
  rw [testBit_foldOr, List.any_eq_true]
  constructor
  · rintro ⟨z,hz,hb⟩
    by_cases hxz : x < z
    · refine ⟨z,hxz,?_⟩
      rw [if_pos hxz] at hb
      exact (pairBits_correct line cand x z lane).mp hb
    · rw [if_neg hxz] at hb
      simp at hb
  · rintro ⟨z,hxz,h⟩
    refine ⟨z,List.mem_finRange z,?_⟩
    rw [if_pos hxz]
    exact (pairBits_correct line cand x z lane).mpr h

theorem conflictPlane_correct (line cand : Fin 13 → Nat) (lane : Nat) :
    (conflictPlane line cand).testBit lane = true ↔
      1 < (planeSet line lane ∩ planeSet cand lane).card := by
  unfold conflictPlane
  rw [testBit_foldOr, List.any_eq_true]
  constructor
  · rintro ⟨x,hx,hinner⟩
    rw [conflictInner_correct] at hinner
    rcases hinner with ⟨z,hxz,h⟩
    rw [Finset.one_lt_card]
    refine ⟨x,?_,z,?_,?_⟩
    · rw [Finset.mem_inter,mem_planeSet,mem_planeSet]; exact ⟨h.1,h.2.1⟩
    · rw [Finset.mem_inter,mem_planeSet,mem_planeSet]; exact ⟨h.2.2.1,h.2.2.2⟩
    · exact ne_of_lt hxz
  · intro hcard
    rw [Finset.one_lt_card] at hcard
    rcases hcard with ⟨x,hx,z,hz,hxne⟩
    rw [Finset.mem_inter,mem_planeSet,mem_planeSet] at hx hz
    have hor : x < z ∨ z < x := by
      rcases lt_or_gt_of_ne hxne with hlt|hgt
      · exact Or.inl hlt
      · exact Or.inr hgt
    cases hor with
    | inl hxz =>
      refine ⟨x,List.mem_finRange x,?_⟩
      rw [conflictInner_correct]
      exact ⟨z,hxz,hx.1,hx.2,hz.1,hz.2⟩
    | inr hzx =>
      refine ⟨z,List.mem_finRange z,?_⟩
      rw [conflictInner_correct]
      exact ⟨x,hzx,hz.1,hz.2,hx.1,hx.2⟩

end E19PlaneGeometry
