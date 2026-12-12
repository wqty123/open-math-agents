import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Logic.Equiv.Fintype

/-!
Subtype-based transport for six-block clique cores.

This is the cleanest interface for the fifteen-core classification: once the classification
has produced an incidence-preserving equivalence of the two core supports, extension to an
ambient permutation is exactly Mathlib's `Equiv.extendSubtype`.  In particular, private
vertices only need to be included in the support equivalence; no ordering or enumeration of
those vertices is needed here.
-/

namespace E19TransportSubtype

open Finset
open scoped Classical

abbrev Fam := Finset (Finset (Fin 13))

def sixSupport (A : Fin 6 → Finset (Fin 13)) : Finset (Fin 13) :=
  (Finset.univ : Finset (Fin 6)).biUnion A


/-- Incidence signature of a vertex in a six-block family. -/
def incSet (A : Fin 6 → Finset (Fin 13)) (z : Fin 13) : Finset (Fin 6) :=
  (Finset.univ : Finset (Fin 6)).filter fun i => z ∈ A i

lemma mem_incSet {A : Fin 6 → Finset (Fin 13)} {z : Fin 13} {i : Fin 6} :
    i ∈ incSet A z ↔ z ∈ A i := by
  simp [incSet]

theorem mem_sixSupport_of_mem_block {A : Fin 6 → Finset (Fin 13)}
    {i : Fin 6} {z : Fin 13} (hz : z ∈ A i) : z ∈ sixSupport A := by
  rw [sixSupport, Finset.mem_biUnion]
  exact ⟨i, Finset.mem_univ i, hz⟩

theorem six_block_transport_exact
    (rep inp : Fin 6 → Finset (Fin 13))
    (e : {z // z ∈ sixSupport rep} ≃ {z // z ∈ sixSupport inp})
    (hmem : ∀ z : {z // z ∈ sixSupport rep}, ∀ i : Fin 6,
      z.1 ∈ rep i ↔ (e z).1 ∈ inp i) :
    ∃ σ : Fin 13 ≃ Fin 13,
      ∀ i : Fin 6, (rep i).map σ.toEmbedding = inp i := by
  let σ : Fin 13 ≃ Fin 13 := Equiv.extendSubtype e
  refine ⟨σ, ?_⟩
  intro i
  apply Finset.ext
  intro z
  constructor
  · intro hz
    rcases Finset.mem_map.mp hz with ⟨w, hw, rfl⟩
    have hwS : w ∈ sixSupport rep := mem_sixSupport_of_mem_block hw
    have hout : (e ⟨w, hwS⟩).1 ∈ inp i := (hmem ⟨w, hwS⟩ i).mp hw
    have happ : σ w = (e ⟨w, hwS⟩).1 :=
      Equiv.extendSubtype_apply_of_mem e w hwS
    exact happ.symm ▸ hout
  · intro hz
    have hzS : z ∈ sixSupport inp := mem_sixSupport_of_mem_block hz
    let wsub : {z // z ∈ sixSupport rep} := e.symm ⟨z, hzS⟩
    have hw : wsub.1 ∈ rep i := by
      have h0 : (e wsub).1 ∈ inp i := by
        change (e (e.symm ⟨z, hzS⟩)).1 ∈ inp i
        rw [e.apply_symm_apply]
        exact hz
      exact (hmem wsub i).mpr h0
    apply Finset.mem_map.mpr
    refine ⟨wsub.1, hw, ?_⟩
    change σ wsub.1 = z
    have happ : σ wsub.1 = (e wsub).1 :=
      Equiv.extendSubtype_apply_of_mem e wsub.1 wsub.2
    rw [happ]
    change (e (e.symm ⟨z, hzS⟩)).1 = z
    rw [e.apply_symm_apply]

/-- Incidence-signature form: a support equivalence preserving `incSet` is enough. -/
theorem six_block_transport_exact_of_incSet
    (rep inp : Fin 6 → Finset (Fin 13))
    (e : {z // z ∈ sixSupport rep} ≃ {z // z ∈ sixSupport inp})
    (hinc : ∀ z : {z // z ∈ sixSupport rep},
      incSet rep z.1 = incSet inp (e z).1) :
    ∃ σ : Fin 13 ≃ Fin 13,
      ∀ i : Fin 6, (rep i).map σ.toEmbedding = inp i := by
  apply six_block_transport_exact rep inp e
  intro z i
  have hi := hinc z
  constructor
  · intro hz
    have : i ∈ incSet inp (e z).1 := by
      rw [← hi]
      exact (mem_incSet).mpr hz
    exact (mem_incSet).mp this
  · intro hz
    have : i ∈ incSet rep z.1 := by
      rw [hi]
      exact (mem_incSet).mpr hz
    exact (mem_incSet).mp this

/-- Family-level form of `six_block_transport_exact`. -/
theorem six_block_transport_state
    (rep inp : Fin 6 → Finset (Fin 13))
    (e : {z // z ∈ sixSupport rep} ≃ {z // z ∈ sixSupport inp})
    (hmem : ∀ z : {z // z ∈ sixSupport rep}, ∀ i : Fin 6,
      z.1 ∈ rep i ↔ (e z).1 ∈ inp i) :
    ∃ σ : Fin 13 ≃ Fin 13,
      ((Finset.univ : Finset (Fin 6)).image rep).image (Finset.map σ.toEmbedding) =
        (Finset.univ : Finset (Fin 6)).image inp := by
  obtain ⟨σ, hσ⟩ := six_block_transport_exact rep inp e hmem
  refine ⟨σ, ?_⟩
  apply Finset.ext
  intro B
  constructor
  · intro hB
    rcases Finset.mem_image.mp hB with ⟨C, hC, rfl⟩
    rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_univ i, (hσ i).symm⟩
  · intro hB
    rcases Finset.mem_image.mp hB with ⟨i, _, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨rep i, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · exact hσ i

/-- Family-level incidence-signature form. -/
theorem six_block_transport_state_of_incSet
    (rep inp : Fin 6 → Finset (Fin 13))
    (e : {z // z ∈ sixSupport rep} ≃ {z // z ∈ sixSupport inp})
    (hinc : ∀ z : {z // z ∈ sixSupport rep},
      incSet rep z.1 = incSet inp (e z).1) :
    ∃ σ : Fin 13 ≃ Fin 13,
      ((Finset.univ : Finset (Fin 6)).image rep).image (Finset.map σ.toEmbedding) =
        (Finset.univ : Finset (Fin 6)).image inp := by
  obtain ⟨σ, hσ⟩ := six_block_transport_exact_of_incSet rep inp e hinc
  exact six_block_transport_state rep inp e (by
    intro z i
    have hi := hinc z
    constructor
    · intro hz
      have : i ∈ incSet inp (e z).1 := by
        rw [← hi]
        exact (mem_incSet).mpr hz
      exact (mem_incSet).mp this
    · intro hz
      have : i ∈ incSet rep z.1 := by
        rw [hi]
        exact (mem_incSet).mpr hz
      exact (mem_incSet).mp this)


end E19TransportSubtype
