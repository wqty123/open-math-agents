import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

namespace SizeInterMaximality

variable {V : Type} [DecidableEq V]
open scoped Classical in

def Intersects (a b : Finset V) : Prop := (a ∩ b).Nonempty

instance decIntersects (a b : Finset V) : Decidable (Intersects a b) := by
  unfold Intersects
  infer_instance

theorem intersects_comm (a b : Finset V) : Intersects a b ↔ Intersects b a := by
  unfold Intersects
  rw [Finset.inter_comm]

def interCount (F : Finset (Finset V)) (L : Finset V) : Nat :=
  ∑ m ∈ F, (if m ≠ L ∧ Intersects m L then 1 else 0)

theorem interCount_insert_self (F : Finset (Finset V)) (x : Finset V) (hx : x ∉ F) :
    interCount (insert x F) x = interCount F x := by
  unfold interCount
  rw [Finset.sum_insert hx]
  have hxterm : (if x ≠ x ∧ Intersects x x then 1 else 0) = 0 := by simp
  rw [hxterm, zero_add]

theorem interCount_insert_other (F : Finset (Finset V)) (x m : Finset V)
    (hx : x ∉ F) (hm : m ∈ F) :
    interCount (insert x F) m =
      interCount F m + (if Intersects m x then 1 else 0) := by
  have hxm : x ≠ m := by
    intro h
    subst h
    exact hx hm
  unfold interCount
  rw [Finset.sum_insert hx]
  have hterm : (if x ≠ m ∧ Intersects x m then 1 else 0) =
      (if Intersects m x then 1 else 0) := by
    by_cases hix : Intersects m x
    · have hxi : Intersects x m := (intersects_comm m x).mp hix
      simp [hxm, hix, hxi]
    · have hxi : ¬ Intersects x m := by
        intro h
        exact hix ((intersects_comm x m).mp h)
      simp [hix, hxi]
  rw [hterm]
  omega

def SizeDominates (F : Finset (Finset V)) (x : Finset V) : Prop :=
  ∀ m ∈ F, m.card ≤ x.card

def TiedPass (F : Finset (Finset V)) (x : Finset V) : Prop :=
  ∀ m ∈ F, m.card = x.card →
    interCount F x ≥ interCount F m + (if Intersects m x then 1 else 0)

def MaximalSI (H : Finset (Finset V)) (x : Finset V) : Prop :=
  x ∈ H ∧
    (∀ m ∈ H, m.card ≤ x.card) ∧
    (∀ m ∈ H, m.card = x.card → interCount H m ≤ interCount H x)

/-- The scan's size-plus-tied-intersection test is exactly maximality of the inserted
line in the extended family, with no appeal to linearity or canonicalization. -/
theorem pass_iff_maximalSI_insert (F : Finset (Finset V)) (x : Finset V) (hx : x ∉ F) :
    SizeDominates F x ∧ TiedPass F x ↔ MaximalSI (insert x F) x := by
  constructor
  · rintro ⟨hsz, htie⟩
    constructor
    · exact Finset.mem_insert_self x F
    constructor
    · intro m hm
      rw [Finset.mem_insert] at hm
      cases hm with
      | inl hmx =>
          rw [hmx]
      | inr hmF => exact hsz m hmF
    · intro m hm hcard
      rw [Finset.mem_insert] at hm
      cases hm with
      | inl hmx =>
          rw [hmx]
      | inr hmF =>
          have hxself := interCount_insert_self F x hx
          have hother := interCount_insert_other F x m hx hmF
          have ht := htie m hmF hcard
          rw [hxself, hother]
          exact ht
  · intro hmax
    rcases hmax with ⟨hxH, hszH, htieH⟩
    constructor
    · intro m hmF
      exact hszH m (Finset.mem_insert_of_mem hmF)
    · intro m hmF hcard
      have hxself := interCount_insert_self F x hx
      have hother := interCount_insert_other F x m hx hmF
      have ht := htieH m (Finset.mem_insert_of_mem hmF) hcard
      rw [hxself, hother] at ht
      exact ht

theorem exists_maximalSI (H : Finset (Finset V)) (hn : H.Nonempty) :
    ∃ x, MaximalSI H x := by
  obtain ⟨a, haH, hmaxcard⟩ := Finset.exists_max_image H (fun m : Finset V => m.card) hn
  let T := H.filter (fun m => m.card = a.card)
  have hTnon : T.Nonempty := by
    refine ⟨a, ?_⟩
    simp [T, haH]
  obtain ⟨x, hxT, hmaxcnt⟩ := Finset.exists_max_image T (fun m => interCount H m) hTnon
  have hxH : x ∈ H := (Finset.mem_filter.mp hxT).1
  have hxcard : x.card = a.card := (Finset.mem_filter.mp hxT).2
  refine ⟨x, hxH, ?_, ?_⟩
  · intro m hm
    have hmle : m.card ≤ a.card := hmaxcard m hm
    omega
  · intro m hm hcard
    have hmT : m ∈ T := by
      simp [T, hm]
      omega
    exact hmaxcnt m hmT

#print axioms pass_iff_maximalSI_insert
#print axioms exists_maximalSI

#print axioms interCount_insert_self
#print axioms interCount_insert_other

end SizeInterMaximality
