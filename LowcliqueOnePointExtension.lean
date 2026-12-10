import Mathlib.Tactic
import LowcliqueMissingColor

/-!
# One-point support reduction in the `r=0` high-pair case

If no large block passes through `v`, then the large-block support is contained in the other
twelve vertices.  Under the exact H4 support lower bound this support is therefore exactly
`univ.erase v`.  This is the finite structural entry point to the one-point-extension view.
-/

namespace LowcliqueOnePointExtension

open Finset
open scoped Classical
open LowcliqueHighPairLocalCases
open LowcliqueColorableMasterSplit

/-- Union of all large blocks. -/
def largeSupport (L : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  (L.filter fun b => 3 ≤ b.card).biUnion id

/-- In the `r=0` case, H4's support lower bound forces the large-block support to be exactly
the twelve vertices other than `v`. -/
theorem largeSupport_eq_univ_erase_of_largeRep_zero_of_twelve_le
    (L : Finset (Finset (Fin 13))) (v : Fin 13)
    (hrep0 : largeRep L v = 0)
    (hsupport : 12 ≤ (largeSupport L).card) :
    largeSupport L = Finset.univ.erase v := by
  classical
  have hvnot : v ∉ largeSupport L := by
    intro hv
    rw [largeSupport, Finset.mem_biUnion] at hv
    rcases hv with ⟨B, hB, hvB⟩
    have hBlarge : B ∈ L.filter fun b => 3 ≤ b.card := hB
    have hBinc : B ∈ largeIncident L v := by
      rw [largeIncident, Finset.mem_filter]
      exact ⟨hBlarge, hvB⟩
    have hpos : 0 < largeRep L v := Finset.card_pos.mpr ⟨B, hBinc⟩
    omega
  have hsub : largeSupport L ⊆ Finset.univ.erase v := by
    intro x hx
    by_cases hxv : x = v
    · subst x
      exact False.elim (hvnot hx)
    · exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩
  have hcard_erase : (Finset.univ.erase v : Finset (Fin 13)).card = 12 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v)]
    simp
  apply Finset.eq_of_subset_of_card_le hsub
  rw [hcard_erase]
  exact hsupport

/-- The high-pair `r=0` branch is precisely a twelve-point large-support branch: no large
block contains `v`, all twelve other vertices are in the large support, and `v` has twelve
partners in pair blocks. -/
theorem r0_one_point_support_package
    (L : Finset (Finset (Fin 13)))
    (hrep0 : largeRep L v = 0)
    (hpd : pairDeg L v = 12)
    (hsupport : 12 ≤ (largeSupport L).card) :
    largeSupport L = Finset.univ.erase v ∧
      v ∉ largeSupport L ∧ pairDeg L v = 12 := by
  have hs := largeSupport_eq_univ_erase_of_largeRep_zero_of_twelve_le L v hrep0 hsupport
  refine ⟨hs, ?_, hpd⟩
  rw [hs]
  simp


/-- In the `r=0` case every block through `v` is automatically a star pair: it cannot be large,
and the minimum block-size hypothesis forces it to have exactly two points. -/
theorem exists_star_pair_of_largeRep_zero
    (L : Finset (Finset (Fin 13))) (v : Fin 13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hrep0 : largeRep L v = 0)
    {A : Finset (Fin 13)} (hA : A ∈ L) (hvA : v ∈ A) :
    ∃ x : Fin 13, x ≠ v ∧ A = {v, x} := by
  classical
  have hnotlarge : ¬ 3 ≤ A.card := by
    intro hlarge
    have hinc : A ∈ largeIncident L v := by
      simp [largeIncident, hA, hlarge, hvA]
    have hpos : 0 < largeRep L v := Finset.card_pos.mpr ⟨A, hinc⟩
    omega
  have hge2 : 2 ≤ A.card := hsize A hA
  have hcard2 : A.card = 2 := by omega
  rcases Finset.card_eq_two.mp hcard2 with ⟨x, y, hxy, rfl⟩
  have hvxy : v = x ∨ v = y := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hvA
  rcases hvxy with rfl | rfl
  · refine ⟨y, ?_, ?_⟩
    · exact hxy.symm
    · rfl
  · refine ⟨x, ?_, ?_⟩
    · exact hxy
    · rw [Finset.pair_comm]

/-- Generic one-point extension interface.  If all blocks through `v` are star pairs
`{v,x}`, the blocks avoiding `v` already have a proper coloring, and each outside vertex `x`
carries a color `m x` missing from every residual block through `x`, then injectivity of `m`
is exactly sufficient to color the star pairs and hence the whole family. -/
theorem exists_coloring_onePointExtension
    (L : Finset (Finset (Fin 13))) (v : Fin 13)
    (c0 cstar : Finset (Fin 13) → Fin 13)
    (m : Fin 13 → Fin 13)
    (hstar : ∀ A ∈ L, v ∈ A → ∃ x : Fin 13, x ≠ v ∧ A = {v, x})
    (hcstar : ∀ x : Fin 13, x ≠ v → cstar {v, x} = m x)
    (hminj : ∀ x y : Fin 13, x ≠ v → y ≠ v → m x = m y → x = y)
    (hproper0 : ∀ a ∈ L, ∀ b ∈ L, v ∉ a → v ∉ b →
      a ≠ b → (a ∩ b).Nonempty → c0 a ≠ c0 b)
    (hmissing : ∀ x : Fin 13, x ≠ v → ∀ B ∈ L, v ∉ B → x ∈ B → c0 B ≠ m x) :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  use fun A => if v ∈ A then cstar A else c0 A
  intro a ha b hb hne hmeet
  change (if v ∈ a then cstar a else c0 a) ≠ (if v ∈ b then cstar b else c0 b)
  by_cases hva : v ∈ a
  · by_cases hvb : v ∈ b
    · rw [if_pos hva, if_pos hvb]
      rcases hstar a ha hva with ⟨x, hxv, rax⟩
      rcases hstar b hb hvb with ⟨y, hyv, rby⟩
      subst a; subst b
      rw [hcstar x hxv, hcstar y hyv]
      intro hxy
      have hxyv : x = y := hminj x y hxv hyv hxy
      subst y
      exact hne rfl
    · rw [if_pos hva, if_neg hvb]
      rcases hstar a ha hva with ⟨x, hxv, rax⟩
      subst a
      rw [hcstar x hxv]
      obtain ⟨z, hz⟩ := hmeet
      have hza : z ∈ ({v, x} : Finset (Fin 13)) := (Finset.mem_inter.mp hz).1
      have hzb : z ∈ b := (Finset.mem_inter.mp hz).2
      have zval : z = v ∨ z = x := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hza
      have hzx : z = x := by
        rcases zval with hzv | hzx
        · subst z
          exact False.elim (hvb hzb)
        · exact hzx
      subst z
      have hm := hmissing x hxv b hb hvb hzb
      exact hm.symm
  · by_cases hvb : v ∈ b
    · rw [if_neg hva, if_pos hvb]
      rcases hstar b hb hvb with ⟨y, hyv, rby⟩
      subst b
      rw [hcstar y hyv]
      obtain ⟨z, hz⟩ := hmeet
      have hza : z ∈ a := (Finset.mem_inter.mp hz).1
      have hzb : z ∈ ({v, y} : Finset (Fin 13)) := (Finset.mem_inter.mp hz).2
      have zval : z = v ∨ z = y := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hzb
      have hzy : z = y := by
        rcases zval with hzv | hzy
        · subst z
          exact False.elim (hva hza)
        · exact hzy
      subst z
      exact hmissing y hyv a ha hva hza
    · rw [if_neg hva, if_neg hvb]
      exact hproper0 a ha b hb hva hvb hne hmeet


/-- If the large support has exactly twelve points in the thirteen-point universe, its unique
outside point is an `r=0,p=12` high-pair vertex.  Thus every support-12 exact-H4 instance is
in the one-point-extension lane; the `r=1/2` local cases can occur only in support-13 instances. -/
theorem exists_r0_highPair_vertex_of_largeSupport_card12
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupport12 : (largeSupport L).card = 12) :
    ∃ v : Fin 13, v ∉ largeSupport L ∧ largeRep L v = 0 ∧ pairDeg L v = 12 := by
  classical
  have hcomp_card : ((Finset.univ \ largeSupport L) : Finset (Fin 13)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [hsupport12]
  obtain ⟨v, hvcomp⟩ := Finset.card_eq_one.mp hcomp_card
  have hvcompmem : v ∈ (Finset.univ \ largeSupport L : Finset (Fin 13)) := by
    rw [hvcomp]; simp
  have hvnot : v ∉ largeSupport L := (Finset.mem_sdiff.mp hvcompmem).2
  refine ⟨v, hvnot, ?_, ?_⟩
  · rw [largeRep, Finset.card_eq_zero]
    ext B
    simp [largeIncident]
    intro hBlin hBlarge hvB
    have hBlarge' : B ∈ L.filter fun b => 3 ≤ b.card := Finset.mem_filter.mpr ⟨hBlin, hBlarge⟩
    have hvsupp : v ∈ largeSupport L := by
      rw [largeSupport, Finset.mem_biUnion]
      exact ⟨B, hBlarge', hvB⟩
    exact hvnot hvsupp
  · have hid0 := pairDegree_add_large_excess_eq_twelve L hsize hlin hcov v
    have hid : pairDeg L v + largeExcess L v = 12 := by
      simpa [pairDeg, largeExcess, largeIncident] using hid0
    have hrep0 : largeRep L v = 0 := by
      rw [largeRep, Finset.card_eq_zero]
      ext B
      simp [largeIncident]
      intro hBlin hBlarge hvB
      have hBlarge' : B ∈ L.filter fun b => 3 ≤ b.card := Finset.mem_filter.mpr ⟨hBlin, hBlarge⟩
      have hvsupp : v ∈ largeSupport L := by
        rw [largeSupport, Finset.mem_biUnion]
        exact ⟨B, hBlarge', hvB⟩
      exact hvnot hvsupp
    have hincEmpty : largeIncident L v = ∅ := by
      rw [← Finset.card_eq_zero]
      exact hrep0
    have hex0 : largeExcess L v = 0 := by
      rw [largeExcess, hincEmpty]
      simp
    omega

#print axioms exists_r0_highPair_vertex_of_largeSupport_card12

#print axioms exists_star_pair_of_largeRep_zero
#print axioms exists_coloring_onePointExtension

#print axioms largeSupport_eq_univ_erase_of_largeRep_zero_of_twelve_le
#print axioms r0_one_point_support_package

end LowcliqueOnePointExtension
