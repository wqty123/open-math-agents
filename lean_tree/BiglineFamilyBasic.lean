import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Nat.Defs
import PermutationAction

namespace BiglineFamilyBasic

variable {V : Type} [DecidableEq V]
open PermutationAction

/-- Pair-completion cost of one big line: triples cost 2, quadruples 5, quintuples 9. -/
def lineCost (L : Finset V) : Nat :=
  L.card * (L.card - 1) / 2 - 1

def familyCost (F : Finset (Finset V)) : Nat :=
  F.sum lineCost

/-- The linear-space pairwise intersection condition. -/
def LinearFamily (F : Finset (Finset V)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1

/-- Big lines in the dense Erdős-19 enumeration have sizes three through five. -/
def SizeRange (F : Finset (Finset V)) : Prop :=
  ∀ L ∈ F, 3 ≤ L.card ∧ L.card ≤ 5

theorem lineCost_permLine (π : Equiv.Perm V) (L : Finset V) :
    lineCost (permLine π L) = lineCost L := by
  unfold lineCost
  rw [permLine_card]

theorem familyCost_permFamily (π : Equiv.Perm V) (F : Finset (Finset V)) :
    familyCost (permFamily π F) = familyCost F := by
  unfold familyCost permFamily
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x hx
    exact lineCost_permLine π x
  · intro x hx y hy hxy
    exact permLine_injective π hxy

theorem familyCost_erase_le (F : Finset (Finset V)) (x : Finset V) :
    familyCost (F.erase x) ≤ familyCost F := by
  unfold familyCost
  exact Finset.sum_le_sum_of_subset (Finset.erase_subset x F)

theorem permLine_inter_card (π : Equiv.Perm V) (a b : Finset V) :
    (permLine π a ∩ permLine π b).card = (a ∩ b).card := by
  rw [permLine_inter]
  exact permLine_card π (a ∩ b)

theorem linearFamily_permFamily_of_linear (π : Equiv.Perm V) (F : Finset (Finset V))
    (h : LinearFamily F) : LinearFamily (permFamily π F) := by
  intro A hA B hB hne
  rw [mem_permFamily] at hA hB
  rcases hA with ⟨a, ha, rfl⟩
  rcases hB with ⟨b, hb, rfl⟩
  rw [permLine_inter_card]
  apply h a ha b hb
  intro hab
  apply hne
  rw [hab]

theorem linearFamily_permFamily_iff (π : Equiv.Perm V) (F : Finset (Finset V)) :
    LinearFamily (permFamily π F) ↔ LinearFamily F := by
  constructor
  · intro h
    have hback := linearFamily_permFamily_of_linear π.symm (permFamily π F) h
    rwa [permFamily_symm_right] at hback
  · intro h
    exact linearFamily_permFamily_of_linear π F h

theorem sizeRange_permFamily_of_range (π : Equiv.Perm V) (F : Finset (Finset V))
    (h : SizeRange F) : SizeRange (permFamily π F) := by
  intro A hA
  rw [mem_permFamily] at hA
  rcases hA with ⟨a, ha, rfl⟩
  rw [permLine_card]
  exact h a ha

theorem sizeRange_permFamily_iff (π : Equiv.Perm V) (F : Finset (Finset V)) :
    SizeRange (permFamily π F) ↔ SizeRange F := by
  constructor
  · intro h
    have hback := sizeRange_permFamily_of_range π.symm (permFamily π F) h
    rwa [permFamily_symm_right] at hback
  · intro h
    exact sizeRange_permFamily_of_range π F h

/-- Base validity predicate for the dense big-line enumeration: size-three-to-five lines,
pairwise intersections at most one, and total pair-completion cost within budget 23.
Support lower bounds and colorability are terminal/target properties, not hereditary scan
validity. -/
def ValidBigline (F : Finset (Finset V)) : Prop :=
  SizeRange F ∧ LinearFamily F ∧ familyCost F ≤ 23

theorem linearFamily_erase (F : Finset (Finset V)) (x : Finset V) :
    LinearFamily F → LinearFamily (F.erase x) := by
  intro h a ha b hb hne
  exact h a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne

theorem sizeRange_erase (F : Finset (Finset V)) (x : Finset V) :
    SizeRange F → SizeRange (F.erase x) := by
  intro h L hL
  exact h L (Finset.mem_of_mem_erase hL)

theorem validBigline_erase (H : Finset (Finset V)) (x : Finset V) :
    ValidBigline H → ValidBigline (H.erase x) := by
  intro hv
  rcases hv with ⟨hsz, hlin, hcost⟩
  exact ⟨sizeRange_erase H x hsz, linearFamily_erase H x hlin,
    (familyCost_erase_le H x).trans hcost⟩

theorem validBigline_permFamily_iff (π : Equiv.Perm V) (F : Finset (Finset V)) :
    ValidBigline (permFamily π F) ↔ ValidBigline F := by
  unfold ValidBigline
  rw [sizeRange_permFamily_iff, linearFamily_permFamily_iff, familyCost_permFamily]

theorem familyCost_insert (F : Finset (Finset V)) (x : Finset V) (hx : x ∉ F) :
    familyCost (insert x F) = lineCost x + familyCost F := by
  unfold familyCost
  exact Finset.sum_insert hx

theorem validBigline_insert (F : Finset (Finset V)) (x : Finset V)
    (hxnot : x ∉ F)
    (hxsz : 3 ≤ x.card ∧ x.card ≤ 5)
    (hv : ValidBigline F)
    (hpair : ∀ m ∈ F, (x ∩ m).card ≤ 1)
    (hcost : lineCost x + familyCost F ≤ 23) :
    ValidBigline (insert x F) := by
  rcases hv with ⟨hsz, hlin, hfcost⟩
  constructor
  · intro L hL
    rw [Finset.mem_insert] at hL
    rcases hL with rfl | hL
    · exact hxsz
    · exact hsz L hL
  constructor
  · intro a ha b hb hne
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | haF <;> rcases hb with rfl | hbF
    · exact absurd rfl hne
    · exact hpair b hbF
    · rw [Finset.inter_comm]
      exact hpair a haF
    · exact hlin a haF b hbF hne
  · rw [familyCost_insert F x hxnot]
    exact hcost

theorem lineCost_ge_two_of_size_range (L : Finset V) (h3 : 3 ≤ L.card) (h5 : L.card ≤ 5) :
    2 ≤ lineCost L := by
  unfold lineCost
  have hsub : 2 ≤ L.card - 1 := by omega
  have hsq : 3 * 2 ≤ L.card * (L.card - 1) := by
    exact Nat.mul_le_mul h3 hsub
  have hdiv : 3 ≤ L.card * (L.card - 1) / 2 := by
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hsq
  omega

theorem two_mul_card_le_familyCost (F : Finset (Finset V)) (h : SizeRange F) :
    2 * F.card ≤ familyCost F := by
  unfold familyCost
  calc
    2 * F.card = ∑ _L ∈ F, 2 := by
      rw [Finset.sum_const]
      simp [Nat.nsmul_eq_mul]
      omega
    _ ≤ ∑ L ∈ F, lineCost L := by
      apply Finset.sum_le_sum
      intro L hL
      exact lineCost_ge_two_of_size_range L (h L hL).1 (h L hL).2

theorem card_le_eleven_of_validBigline (F : Finset (Finset V)) (h : ValidBigline F) :
    F.card ≤ 11 := by
  rcases h with ⟨hsz, _hlin, hcost⟩
  have h2 := two_mul_card_le_familyCost F hsz
  omega

#print axioms card_le_eleven_of_validBigline

#print axioms validBigline_insert

#print axioms validBigline_erase
#print axioms validBigline_permFamily_iff

#print axioms familyCost_permFamily
#print axioms linearFamily_permFamily_iff
#print axioms sizeRange_permFamily_iff

end BiglineFamilyBasic
