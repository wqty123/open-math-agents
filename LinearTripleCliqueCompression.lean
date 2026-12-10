import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
Elementary compression theorem for line graphs of linear triple systems.

A clique in the line graph is a pairwise-intersecting family of triples.  If the
family has no common vertex, linearity bounds all vertex degrees by 3, after which
counting incidences around any one triple bounds the family by 7.  Hence every
line-graph clique is either a star or one of at most seven triples.
-/

namespace E19TripleClique

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Degree of a point in a family of finite sets. -/
def deg (F : Finset (Finset α)) (x : α) : ℕ :=
  (F.filter fun E => x ∈ E).card

/-- Existence and uniqueness of the intersection point of two intersecting linear sets. -/
lemma interPoint_existsUnique (A B : Finset α) (h : (A ∩ B).card = 1) :
    ∃! x, x ∈ A ∩ B ∧ True := by
  have hu := Finset.card_eq_one_iff_existsUnique.mp h
  obtain ⟨x,hx,uniq⟩ := hu
  refine ⟨x, ⟨hx, trivial⟩, ?_⟩
  intro y hy
  exact uniq y hy.1

/-- The unique intersection point of two distinct intersecting linear sets. -/
noncomputable def interPoint (A B : Finset α) (h : (A ∩ B).card = 1) : α :=
  (A ∩ B).choose (fun _ : α => True) (interPoint_existsUnique A B h)

lemma interPoint_mem_inter (A B : Finset α) (h : (A ∩ B).card = 1) :
    interPoint A B h ∈ A ∩ B := by
  unfold interPoint
  exact Finset.choose_mem (fun _ : α => True) (A ∩ B) (interPoint_existsUnique A B h)

lemma interPoint_mem_left (A B : Finset α) (h : (A ∩ B).card = 1) :
    interPoint A B h ∈ A :=
  (Finset.mem_inter.mp (interPoint_mem_inter A B h)).1

lemma interPoint_mem_right (A B : Finset α) (h : (A ∩ B).card = 1) :
    interPoint A B h ∈ B :=
  (Finset.mem_inter.mp (interPoint_mem_inter A B h)).2

lemma interPoint_unique (A B : Finset α) (h : (A ∩ B).card = 1)
    {x : α} (hx : x ∈ A ∩ B) : x = interPoint A B h := by
  unfold interPoint
  symm
  rw [Finset.choose_eq_iff]
  exact ⟨hx, trivial⟩

/-- Intersecting linear sets meet in exactly one point. -/
lemma inter_card_eq_one {F : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (intersecting : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty)
    {A B : Finset α} (hA : A ∈ F) (hB : B ∈ F) (hne : A ≠ B) :
    (A ∩ B).card = 1 := by
  have hpos : 0 < (A ∩ B).card := Finset.card_pos.mpr (intersecting A hA B hB hne)
  have hle := linear A hA B hB hne
  omega


/-- In a pairwise-intersecting linear triple family with no common point, every point has
degree at most three. -/
lemma deg_le_three_of_no_common_point {F : Finset (Finset α)}
    (rank3 : ∀ E ∈ F, E.card = 3)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (intersecting : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty)
    (no_common : ¬ ∃ x, ∀ E ∈ F, x ∈ E) (x : α) :
    deg F x ≤ 3 := by
  classical
  by_contra hnot
  have hge : 4 ≤ deg F x := by omega
  have hnotall : ¬ ∀ E ∈ F, x ∈ E := by
    intro hall
    exact no_common ⟨x, hall⟩
  push Not at hnotall
  obtain ⟨E,hE,hxE⟩ := hnotall
  let S := F.filter fun B => x ∈ B
  have hSF : ∀ B ∈ S, B ∈ F := by
    intro B hB
    exact (Finset.mem_filter.mp hB).1
  have hSx : ∀ B ∈ S, x ∈ B := by
    intro B hB
    exact (Finset.mem_filter.mp hB).2
  let pointOf (B : {B // B ∈ S}) : {y // y ∈ E} :=
    let hBF := hSF B.1 B.2
    let hxB := hSx B.1 B.2
    let hne : B.1 ≠ E := by
      intro hEq
      subst hEq
      exact hxE hxB
    let hI := inter_card_eq_one linear intersecting hBF hE hne
    ⟨interPoint B.1 E hI, interPoint_mem_right B.1 E hI⟩
  have pointOf_injective : Function.Injective pointOf := by
    intro U V hUV
    apply Subtype.ext
    by_contra hdiff
    have hUF : U.1 ∈ F := hSF U.1 U.2
    have hVF : V.1 ∈ F := hSF V.1 V.2
    have hxU : x ∈ U.1 := hSx U.1 U.2
    have hxV : x ∈ V.1 := hSx V.1 V.2
    have hUne : U.1 ≠ E := by
      intro hEq
      subst hEq
      exact hxE hxU
    have hVne : V.1 ≠ E := by
      intro hEq
      subst hEq
      exact hxE hxV
    let hIU := inter_card_eq_one linear intersecting hUF hE hUne
    let hIV := inter_card_eq_one linear intersecting hVF hE hVne
    have hpoint : interPoint U.1 E hIU = interPoint V.1 E hIV := by
      exact congrArg Subtype.val hUV
    have hxI : x ∈ U.1 ∩ V.1 := Finset.mem_inter.mpr ⟨hxU, hxV⟩
    have hpV : interPoint U.1 E hIU ∈ V.1 := by
      rw [hpoint]
      exact interPoint_mem_left V.1 E hIV
    have hpI : interPoint U.1 E hIU ∈ U.1 ∩ V.1 :=
      Finset.mem_inter.mpr ⟨interPoint_mem_left U.1 E hIU, hpV⟩
    have hle1 := linear U.1 hUF V.1 hVF hdiff
    have hx_eq_p : x = interPoint U.1 E hIU :=
      Finset.card_le_one.mp hle1 x hxI (interPoint U.1 E hIU) hpI
    have hpE : interPoint U.1 E hIU ∈ E := interPoint_mem_right U.1 E hIU
    exact hxE (hx_eq_p ▸ hpE)
  have hcardle : S.card ≤ E.card := by
    rw [← Fintype.card_coe S, ← Fintype.card_coe E]
    exact Fintype.card_le_of_injective pointOf pointOf_injective
  have hEcard : E.card = 3 := rank3 E hE
  have hScard : S.card = deg F x := rfl
  omega


/-- Count the non-`E₀` edges by their unique intersection point with `E₀`. -/
lemma card_erase_eq_sum_fiber {F : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (intersecting : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty)
    {E₀ : Finset α} (hE₀ : E₀ ∈ F) :
    (F.erase E₀).card =
      ∑ x ∈ E₀, ((F.erase E₀).filter fun B => x ∈ B).card := by
  classical
  calc (F.erase E₀).card
      = ∑ B ∈ F.erase E₀, 1 := by simp
    _ = ∑ B ∈ F.erase E₀, (B ∩ E₀).card := by
        refine sum_congr rfl fun B hB => ?_
        have hBF : B ∈ F := (Finset.mem_erase.mp hB).2
        have hne : B ≠ E₀ := (Finset.mem_erase.mp hB).1
        exact (inter_card_eq_one linear intersecting hBF hE₀ hne).symm
    _ = ∑ B ∈ F.erase E₀, ∑ x ∈ E₀, (if x ∈ B then 1 else 0) := by
        refine sum_congr rfl fun B hB => ?_
        have hcap : B ∩ E₀ = E₀.filter (fun x => x ∈ B) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_filter]
          constructor
          · intro h
            exact ⟨h.2, h.1⟩
          · intro h
            exact ⟨h.2, h.1⟩
        rw [hcap, card_filter]
    _ = ∑ x ∈ E₀, ∑ B ∈ F.erase E₀, (if x ∈ B then 1 else 0) := Finset.sum_comm
    _ = ∑ x ∈ E₀, ((F.erase E₀).filter fun B => x ∈ B).card := by
        refine sum_congr rfl fun x hx => ?_
        rw [card_filter]

/-- Removing a member containing `x` reduces its degree-filter cardinality by one. -/
lemma erase_filter_card_add_one {F : Finset (Finset α)}
    {E₀ : Finset α} (hE₀ : E₀ ∈ F) {x : α} (hx : x ∈ E₀) :
    ((F.erase E₀).filter fun B => x ∈ B).card + 1 = deg F x := by
  classical
  have heq : (F.erase E₀).filter (fun B => x ∈ B) =
      (F.filter fun B => x ∈ B).erase E₀ := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [heq, Finset.card_erase_of_mem]
  · have hpos : 0 < (F.filter fun B => x ∈ B).card :=
      Finset.card_pos.mpr ⟨E₀, Finset.mem_filter.mpr ⟨hE₀, hx⟩⟩
    dsimp [deg]
    omega
  · exact Finset.mem_filter.mpr ⟨hE₀, hx⟩

/-- A pairwise-intersecting linear triple family with no common point has at most
seven edges. -/
theorem card_le_seven_of_linear_intersecting_no_common_point {F : Finset (Finset α)}
    (rank3 : ∀ E ∈ F, E.card = 3)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (intersecting : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty)
    (no_common : ¬ ∃ x, ∀ E ∈ F, x ∈ E) :
    F.card ≤ 7 := by
  classical
  by_cases hF : F.Nonempty
  · obtain ⟨E₀,hE₀⟩ := hF
    have hcount := card_erase_eq_sum_fiber linear intersecting hE₀
    have hdeg3 : ∀ x, deg F x ≤ 3 :=
      fun x => deg_le_three_of_no_common_point rank3 linear intersecting no_common x
    have hfiber : ∀ x ∈ E₀, ((F.erase E₀).filter fun B => x ∈ B).card ≤ 2 := by
      intro x hx
      have hplus := erase_filter_card_add_one hE₀ hx
      have hd := hdeg3 x
      omega
    have hsum_le : (∑ x ∈ E₀, ((F.erase E₀).filter fun B => x ∈ B).card) ≤
        ∑ _x ∈ E₀, 2 := Finset.sum_le_sum hfiber
    have hE0card : E₀.card = 3 := rank3 E₀ hE₀
    have herase : (F.erase E₀).card ≤ 6 := by
      rw [hcount]
      rw [Finset.sum_const] at hsum_le
      simp at hsum_le
      omega
    have hcard_erase := Finset.card_erase_of_mem hE₀
    omega
  · have hempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    simp [hempty]

/-- Dichotomy form: a pairwise-intersecting linear triple family is either a star or
has at most seven edges. -/
theorem star_or_card_le_seven {F : Finset (Finset α)}
    (rank3 : ∀ E ∈ F, E.card = 3)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (intersecting : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).Nonempty) :
    (∃ x, ∀ E ∈ F, x ∈ E) ∨ F.card ≤ 7 := by
  by_cases hstar : ∃ x, ∀ E ∈ F, x ∈ E
  · exact Or.inl hstar
  · exact Or.inr (card_le_seven_of_linear_intersecting_no_common_point
      rank3 linear intersecting hstar)

/-- Clique compression form used for line graphs: any pairwise-intersecting subfamily of a
linear triple system either lies in one vertex star, hence is bounded by maximum degree, or has
at most seven edges. -/
theorem intersecting_subfamily_card_le_maxDegree_or_seven {F K : Finset (Finset α)} {D : ℕ}
    (rank3 : ∀ E ∈ F, E.card = 3)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (hKF : K ⊆ F)
    (intersectingK : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty)
    (hdeg : ∀ x, deg F x ≤ D) :
    K.card ≤ max D 7 := by
  classical
  by_cases hstar : ∃ x, ∀ E ∈ K, x ∈ E
  · obtain ⟨x, hx⟩ := hstar
    have hsub : K ⊆ F.filter fun E => x ∈ E := by
      intro E hE
      exact Finset.mem_filter.mpr ⟨hKF hE, hx E hE⟩
    have hle : K.card ≤ deg F x := Finset.card_le_card hsub
    exact (hle.trans (hdeg x)).trans (Nat.le_max_left D 7)
  · have rank3K : ∀ E ∈ K, E.card = 3 := fun E hE => rank3 E (hKF hE)
    have linearK : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1 :=
      fun A hA B hB hne => linear A (hKF hA) B (hKF hB) hne
    have h7 := card_le_seven_of_linear_intersecting_no_common_point
      rank3K linearK intersectingK hstar
    exact h7.trans (Nat.le_max_right D 7)


end E19TripleClique
