import E19m.PBD6IncidenceBridge
import E19m.PBD6TransportRelabel

/-!
Generic census→padding→vertex-transport composition.

The hypotheses are deliberately explicit about direction.  Census produces a forward
core-label permutation `e : input → canonical` satisfying
`states i = img e (incTypes inp)`.  Padding positive inversion then chooses a joint
orbit representative and a corrected forward permutation `ρ`; private counts are consumed
in the opposite, pullback-correct orientation `padPullback inputPrivate ρ.symm = repPrivate`.
The output is a vertex permutation mapping representative blocks (in forward indexing)
exactly onto the input blocks.
-/

open Finset E19IncidencePBD E19PBD6Data E19PBD6Sat E19PBD6Census E19PBD6ExactCensus
open E19PBD6IncidenceBridge E19PBD6TransportRelabel

namespace E19PBD6CensusTransport

theorem img_trans (e f : Fin 6 ≃ Fin 6) (W : E19PBD6Sat.Fam) :
    img (e.trans f) W = img f (img e W) := by
  ext B
  simp [img, Equiv.trans_toEmbedding, Finset.map_map]

theorem img_refl (W : E19PBD6Sat.Fam) : img (Equiv.refl (Fin 6)) W = W := by
  ext B
  simp [img]

theorem img_symm_of_img_eq (e : Fin 6 ≃ Fin 6) (W : E19PBD6Sat.Fam)
    (h : img e W = W) : W = img e.symm W := by
  calc
    W = img (e.trans e.symm) W := by
      rw [Equiv.self_trans_symm]
      exact (img_refl W).symm
    _ = img e.symm (img e W) := img_trans e e.symm W
    _ = img e.symm W := by rw [h]

/-- Padding-positive-inversion interface.  The padding representative is an additional
joint `(design,private-vector)` orbit index `r`, and `ρ` is the corrected forward
input→representative core-label permutation.  Positive inversion must supply exactly the two
local facts needed by transport: forward incidence-type equality and pullback-correct private
counts.  All vertex-population/transport mathematics is closed here. -/
theorem census_transport_with_padding_inversion {ι : Type*}
    (inp : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (hpair : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).Nonempty)
    (repOf : ι → Fin 6 → Finset (Fin 13))
    (hrepLin : ∀ r : ι, ∀ i j : Fin 6, i ≠ j →
      ((repOf r i) ∩ (repOf r j)).card ≤ 1)
    (hpadInv : ∀ (ni : Fin nodes.length) (e : Fin 6 ≃ Fin 6),
      states ni = img e (incTypes inp) → ni.val ∈ exactIndices →
      ∃ r : ι, ∃ ρ : Fin 6 ≃ Fin 6,
        incTypes (repOf r) = (incTypes inp).image (Finset.map ρ.toEmbedding) ∧
        padPullback (fun i => (privateVertices inp i).card) ρ.symm =
          fun j => (privateVertices (repOf r) j).card) :
    ∃ ni : Fin nodes.length, ∃ r : ι, ∃ e ρ : Fin 6 ≃ Fin 6, ∃ σ : Fin 13 ≃ Fin 13,
      states ni = img e (incTypes inp) ∧ ni.val ∈ exactIndices ∧
        ∀ i : Fin 6, ((repOf r) (ρ i)).map σ.toEmbedding = inp i := by
  classical
  obtain ⟨ni, e, hcensus, hexact⟩ := incidence_types_census inp hlin hpair
  obtain ⟨r, ρ, hdesign, hpad⟩ := hpadInv ni e hcensus hexact
  obtain ⟨σ, hσ⟩ := exists_perm_transport_blocks_input_indexed_of_pullback
    (repOf r) inp (hrepLin r) hlin ρ hdesign hpad
  exact ⟨ni, r, e, ρ, σ, hcensus, hexact, hσ⟩

/-- Direct automorphism-witness version of positive inversion.  This is the intended
consumer interface for corrected forward witnesses `actPad ... perm = rep`: `perm` is
forward on both incidence masks and padding values, so the corrected input→representative
permutation is `ρ = e.trans perm`.  Functionally the padding vector is still inverse-pullback;
`hcanonical` is intentionally definitional (`padPullback inputPrivate e.symm`), while the
orbit witness supplies the second inverse-pullback by `perm.symm`. -/
theorem census_transport_with_automorphism_padding {ι : Type*}
    (inp : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (hpair : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).Nonempty)
    (repOf : ι → Fin 6 → Finset (Fin 13))
    (hrepLin : ∀ r : ι, ∀ i j : Fin 6, i ≠ j →
      ((repOf r i) ∩ (repOf r j)).card ≤ 1)
    (hpadInv : ∀ (ni : Fin nodes.length) (e : Fin 6 ≃ Fin 6),
      states ni = img e (incTypes inp) → ni.val ∈ exactIndices →
      ∃ r : ι, ∃ perm : Fin 6 ≃ Fin 6,
        incTypes (repOf r) = states ni ∧
        img perm (incTypes (repOf r)) = incTypes (repOf r) ∧
        padPullback
            (padPullback (fun i => (privateVertices inp i).card) e.symm) perm.symm =
          fun j => (privateVertices (repOf r) j).card) :
    ∃ ni : Fin nodes.length, ∃ r : ι, ∃ e ρ : Fin 6 ≃ Fin 6, ∃ σ : Fin 13 ≃ Fin 13,
      states ni = img e (incTypes inp) ∧ ni.val ∈ exactIndices ∧
        ∀ i : Fin 6, ((repOf r) (ρ i)).map σ.toEmbedding = inp i := by
  classical
  obtain ⟨ni, e, hcensus, hexact⟩ := incidence_types_census inp hlin hpair
  obtain ⟨r, perm, htypes, hauto, hpadcomp⟩ := hpadInv ni e hcensus hexact
  let ρ : Fin 6 ≃ Fin 6 := e.trans perm
  have hcomp : img ρ (incTypes inp) = incTypes (repOf r) := by
    calc
      img ρ (incTypes inp) = img perm (img e (incTypes inp)) := by
        exact img_trans e perm (incTypes inp)
      _ = img perm (states ni) := by rw [← hcensus]
      _ = img perm (incTypes (repOf r)) := by rw [← htypes]
      _ = incTypes (repOf r) := hauto
  have hdesign : incTypes (repOf r) =
      (incTypes inp).image (Finset.map ρ.toEmbedding) := hcomp.symm
  have hpad : padPullback (fun i => (privateVertices inp i).card) ρ.symm =
      fun j => (privateVertices (repOf r) j).card := by
    exact pullback_padding_of_forward_automorphism_witness e perm ρ rfl
      (fun i => (privateVertices inp i).card)
      (padPullback (fun i => (privateVertices inp i).card) e.symm)
      (fun j => (privateVertices (repOf r) j).card)
      rfl hpadcomp
  obtain ⟨σ, hσ⟩ := exists_perm_transport_blocks_input_indexed_of_pullback
    (repOf r) inp (hrepLin r) hlin ρ hdesign hpad
  exact ⟨ni, r, e, ρ, σ, hcensus, hexact, hσ⟩

#print axioms census_transport_with_automorphism_padding

#print axioms census_transport_with_padding_inversion

end E19PBD6CensusTransport
