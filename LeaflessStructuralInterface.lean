import BiglineCompletionInterface

/-!
# Leafless pure-triple structural interface

This file isolates the arithmetic and incidence facts behind the leafless-core
routes.  It does not yet prove the leaf-insertion theorem.
-/

namespace SAT2023EFLInterface

open FiniteH4ExactLeafInterface

/-- Big-line incidence of a vertex. -/
def bigIncidenceCount (B : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  (B.filter fun b => v ∈ b).card

/-- Leafless means no vertex lies in exactly one explicit big line. -/
def LeaflessBiglineCore (B : Finset (Finset (Fin 13))) : Prop :=
  ∀ v : Fin 13, bigIncidenceCount B v ≠ 1

/-- Pure-triple explicit core. -/
def PureTripleBiglineCore (B : Finset (Finset (Fin 13))) : Prop :=
  ∀ b ∈ B, b.card = 3

lemma erase_card_two_of_triple_mem {b : Finset (Fin 13)} {v : Fin 13}
    (hb : b.card = 3) (hv : v ∈ b) : (b.erase v).card = 2 := by
  have h := Finset.card_erase_add_one hv
  omega

lemma disjoint_erase_of_linear_triple
    {a b : Finset (Fin 13)} {v : Fin 13}
    (_ha3 : a.card = 3) (_hb3 : b.card = 3)
    (hlin : (a ∩ b).card ≤ 1)
    (hva : v ∈ a) (hvb : v ∈ b) :
    Disjoint (a.erase v) (b.erase v) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  have hxane : x ≠ v := by
    intro h
    subst x
    simp at hxa
  have hxa0 : x ∈ a := by
    have hx := Finset.mem_erase.mp hxa
    exact hx.2
  have hxb0 : x ∈ b := by
    have hx := Finset.mem_erase.mp hxb
    exact hx.2
  have hxinter : x ∈ a ∩ b := Finset.mem_inter.mpr ⟨hxa0, hxb0⟩
  have hvinter : v ∈ a ∩ b := Finset.mem_inter.mpr ⟨hva, hvb⟩
  have htwo : ({x, v} : Finset (Fin 13)) ⊆ a ∩ b := by
    intro y hy
    simp at hy
    rcases hy with rfl | rfl
    · exact hxinter
    · exact hvinter
  have hcard2 : ({x, v} : Finset (Fin 13)).card = 2 := by
    simp [hxane]
  have hle := Finset.card_le_card htwo
  rw [hcard2] at hle
  omega

/-- In a pure-triple linear core, every vertex has big-incidence at most six:
the petals after deleting the vertex are disjoint two-subsets of the other twelve
vertices. -/
theorem bigIncidenceCount_le_six_of_pureTripleLinear
    (B : Finset (Finset (Fin 13)))
    (htriple : PureTripleBiglineCore B)
    (hlin : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a ∩ b).card ≤ 1)
    (v : Fin 13) :
    bigIncidenceCount B v ≤ 6 := by
  classical
  let I : Finset (Finset (Fin 13)) := B.filter fun b => v ∈ b
  let petal : Finset (Fin 13) → Finset (Fin 13) := fun b => b.erase v
  have hdisj : Set.PairwiseDisjoint (↑I : Set (Finset (Fin 13))) petal := by
    intro a ha b hb hne
    have haB : a ∈ B := (Finset.mem_filter.mp ha).1
    have hbB : b ∈ B := (Finset.mem_filter.mp hb).1
    have hva : v ∈ a := (Finset.mem_filter.mp ha).2
    have hvb : v ∈ b := (Finset.mem_filter.mp hb).2
    exact disjoint_erase_of_linear_triple (htriple a haB) (htriple b hbB)
      (hlin a haB b hbB hne) hva hvb
  have hcardP : (I.biUnion petal).card = 2 * I.card := by
    rw [Finset.card_biUnion hdisj]
    calc (∑ u ∈ I, (petal u).card)
        = ∑ u ∈ I, 2 := by
          refine Finset.sum_congr rfl ?_
          intro u hu
          have huB : u ∈ B := (Finset.mem_filter.mp hu).1
          have hvu : v ∈ u := (Finset.mem_filter.mp hu).2
          exact erase_card_two_of_triple_mem (htriple u huB) hvu
      _ = 2 * I.card := by
          rw [Finset.sum_const]
          simp [Nat.mul_comm]
  have hsub : I.biUnion petal ⊆ Finset.univ.erase v := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    have hxne : x ≠ v := (Finset.mem_erase.mp hxu).1
    rw [Finset.mem_erase]
    exact ⟨hxne, Finset.mem_univ x⟩
  have hle12 : (I.biUnion petal).card ≤ 12 := by
    calc (I.biUnion petal).card ≤ (Finset.univ.erase v : Finset (Fin 13)).card :=
          Finset.card_le_card hsub
      _ = 12 := by
          have hcerase := Finset.card_erase_add_one (Finset.mem_univ v)
          have hucard : (Finset.univ : Finset (Fin 13)).card = 13 := by simp
          omega
  rw [hcardP] at hle12
  unfold bigIncidenceCount
  change I.card ≤ 6
  omega

/-- Exact local arithmetic of the leafless list-edge-coloring formulation for a
pure-triple core.  If `ru` and `rv` are the two big-incidence counts, the pair
degrees are `12-2r`, and the number of colors not forbidden at either endpoint
is `13-ru-rv`.  This is exactly one more than the average of the endpoint pair
degrees. -/
theorem triple_leafless_list_card_eq_average_pair_degree_add_one
    (ru rv : ℕ) (hru : ru ≤ 6) (hrv : rv ≤ 6) :
    13 - ru - rv = ((12 - 2 * ru) + (12 - 2 * rv)) / 2 + 1 := by
  omega

/-- The same identity in the minimum-incidence leafless case `ru=rv=2`:
lists of size nine sit exactly at the `Δ+1` threshold for pair-degree-eight
vertices. -/
theorem leafless_degree_two_list_card_eq_nine :
    13 - 2 - 2 = ((12 - 2 * 2) + (12 - 2 * 2)) / 2 + 1 := by
  norm_num

/-- Support arithmetic of a pure-triple leafless core.  If `K` big triples have
support `s`, then `∑(r-2)=3K-2s`; hence support twelve and thirteen give the
small excesses used in the dual degree-sequence split.  This theorem is the
abstract counting skeleton; geometric feasibility constraints are not yet
formalized here. -/
def PureTripleDegreeTypeData (K s excess : ℕ) : Prop :=
  excess + 2 * s = 3 * K ∧ (s = 12 ∨ s = 13)

theorem pureTriple_excess_values_K8 :
    PureTripleDegreeTypeData 8 12 0 := by
  unfold PureTripleDegreeTypeData
  norm_num

theorem pureTriple_excess_values_K9 :
    PureTripleDegreeTypeData 9 12 3 ∧ PureTripleDegreeTypeData 9 13 1 := by
  constructor <;> unfold PureTripleDegreeTypeData <;> norm_num

theorem pureTriple_excess_values_K10 :
    PureTripleDegreeTypeData 10 12 6 ∧ PureTripleDegreeTypeData 10 13 4 := by
  constructor <;> unfold PureTripleDegreeTypeData <;> norm_num

theorem pureTriple_excess_values_K11 :
    PureTripleDegreeTypeData 11 12 9 ∧ PureTripleDegreeTypeData 11 13 7 := by
  constructor <;> unfold PureTripleDegreeTypeData <;> norm_num

#print axioms bigIncidenceCount_le_six_of_pureTripleLinear
#print axioms triple_leafless_list_card_eq_average_pair_degree_add_one

end SAT2023EFLInterface
