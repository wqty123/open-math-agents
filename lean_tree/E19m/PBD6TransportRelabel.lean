import E19m.IncidencePBD

/-!
Core-index relabeling layer for census→padding transport.

`ρ` is always interpreted in the forward coordinate direction: an input incidence type
`q` becomes `q.map ρ`.  The corresponding relabeled six-block family is
`j ↦ inp (ρ.symm j)`.  This file makes the direction explicit and returns transport
equalities indexed both in representative order and in original input order.
-/

open Finset
open scoped Classical

namespace E19PBD6TransportRelabel

open E19IncidencePBD

/-- Reindex the six primal blocks so that input label `i` becomes representative label `ρ i`. -/
def relabelFamily (ρ : Fin 6 ≃ Fin 6) (inp : Fin 6 → Finset (Fin 13)) :
    Fin 6 → Finset (Fin 13) :=
  fun j => inp (ρ.symm j)

theorem incSet_relabelFamily (ρ : Fin 6 ≃ Fin 6) (inp : Fin 6 → Finset (Fin 13)) (z : Fin 13) :
    incSet (relabelFamily ρ inp) z = (incSet inp z).map ρ.toEmbedding := by
  ext j
  simp [mem_incSet, relabelFamily]

theorem relabelFamily_linear (ρ : Fin 6 ≃ Fin 6) (inp : Fin 6 → Finset (Fin 13))
    (hinp : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1) :
    ∀ i j : Fin 6, i ≠ j →
      ((relabelFamily ρ inp i) ∩ (relabelFamily ρ inp j)).card ≤ 1 := by
  intro i j hij
  apply hinp
  intro hs
  exact hij (ρ.symm.injective hs)

theorem incTypes_relabelFamily (ρ : Fin 6 ≃ Fin 6) (inp : Fin 6 → Finset (Fin 13)) :
    incTypes (relabelFamily ρ inp) = (incTypes inp).image (Finset.map ρ.toEmbedding) := by
  classical
  ext q
  constructor
  · intro hq
    obtain ⟨hcard, z, hzq⟩ := mem_incTypes.mp hq
    have hrmem : incSet inp z ∈ incTypes inp := by
      apply mem_incTypes.mpr
      refine ⟨?_, z, rfl⟩
      rw [hzq, incSet_relabelFamily, Finset.card_map] at hcard
      exact hcard
    apply Finset.mem_image.mpr
    refine ⟨incSet inp z, hrmem, ?_⟩
    rw [hzq, incSet_relabelFamily]
  · intro hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hcard, z, hzr⟩ := mem_incTypes.mp hr
    apply mem_incTypes.mpr
    refine ⟨by rw [Finset.card_map]; exact hcard, z, ?_⟩
    rw [incSet_relabelFamily, ← hzr]

theorem privateVertices_relabelFamily (ρ : Fin 6 ≃ Fin 6) (inp : Fin 6 → Finset (Fin 13))
    (j : Fin 6) :
    privateVertices (relabelFamily ρ inp) j = privateVertices inp (ρ.symm j) := by
  ext z
  simp [privateVertices, relabelFamily, incSet_relabelFamily]

/-- Pullback action on private-count vectors.  If `τ = ρ.symm`, the output at canonical
index `j` is the input count at the unique preimage of `j`; this is the correct private-vector
counterpart of forward coordinate action on incidence masks. -/
def padPullback {α : Type*} (pad : Fin 6 → α) (τ : Fin 6 → Fin 6) : Fin 6 → α :=
  fun j => pad (τ j)

theorem forward_count_eq_of_padPullback {α : Type*} [DecidableEq α]
    (ρ : Fin 6 ≃ Fin 6) (inputPad repPad : Fin 6 → α)
    (hpad : padPullback inputPad ρ.symm = repPad) (i : Fin 6) :
    repPad (ρ i) = inputPad i := by
  have h := congrFun hpad (ρ i)
  simp [padPullback] at h
  exact h.symm

/-- Private-count consequence of a correctly oriented padding-vector witness.
If the padding certificate uses the pullback/pullback-correct vector equality
`padPullback inputPrivate ρ.symm = repPrivate`, then the forward count equality required
by point/block transport follows.  This is the explicit direction conversion warned about
in the `actPad` audit. -/
theorem forward_private_count_of_pullback_witness
    (rep inp : Fin 6 → Finset (Fin 13)) (ρ : Fin 6 ≃ Fin 6)
    (hpad : padPullback (fun i => (privateVertices inp i).card) ρ.symm =
      fun j => (privateVertices rep j).card) :
    ∀ i : Fin 6,
      (privateVertices rep (ρ i)).card = (privateVertices inp i).card := by
  intro i
  exact forward_count_eq_of_padPullback ρ
    (fun i => (privateVertices inp i).card)
    (fun j => (privateVertices rep j).card) hpad i

/-- Forward-directed transport theorem.  `hdesign` is the census/padding design equality
in forward coordinate action form, and `hprivate` is the corresponding forward private-count
equality.  The output permutation maps representative support vertices into input vertices. -/
theorem exists_perm_transport_blocks_forward
    (rep inp : Fin 6 → Finset (Fin 13))
    (hrep : ∀ i j : Fin 6, i ≠ j → (rep i ∩ rep j).card ≤ 1)
    (hinp : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (ρ : Fin 6 ≃ Fin 6)
    (hdesign : incTypes rep = (incTypes inp).image (Finset.map ρ.toEmbedding))
    (hprivate : ∀ i : Fin 6,
      (privateVertices rep (ρ i)).card = (privateVertices inp i).card) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ j : Fin 6,
      (rep j).map σ.toEmbedding = inp (ρ.symm j) := by
  classical
  let inpr := relabelFamily ρ inp
  have hinpr : ∀ i j : Fin 6, i ≠ j → (inpr i ∩ inpr j).card ≤ 1 :=
    relabelFamily_linear ρ inp hinp
  have htypes : incTypes rep = incTypes inpr := by
    rw [hdesign, ← incTypes_relabelFamily ρ inp]
  have hpriv : ∀ j : Fin 6, (privateVertices rep j).card = (privateVertices inpr j).card := by
    intro j
    have h := hprivate (ρ.symm j)
    rw [ρ.apply_symm_apply] at h
    rw [h, privateVertices_relabelFamily]
  exact exists_perm_transport_blocks_of_core_data rep inpr hrep hinpr htypes hpriv

/-- The same transport in original input indexing: representative block `ρ i` maps exactly
onto input block `i`.  This is the orientation needed when census produces input→canonical. -/
theorem exists_perm_transport_blocks_input_indexed
    (rep inp : Fin 6 → Finset (Fin 13))
    (hrep : ∀ i j : Fin 6, i ≠ j → (rep i ∩ rep j).card ≤ 1)
    (hinp : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (ρ : Fin 6 ≃ Fin 6)
    (hdesign : incTypes rep = (incTypes inp).image (Finset.map ρ.toEmbedding))
    (hprivate : ∀ i : Fin 6,
      (privateVertices rep (ρ i)).card = (privateVertices inp i).card) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ i : Fin 6,
      (rep (ρ i)).map σ.toEmbedding = inp i := by
  obtain ⟨σ, hσ⟩ := exists_perm_transport_blocks_forward rep inp hrep hinp ρ hdesign hprivate
  refine ⟨σ, fun i => ?_⟩
  have h := hσ (ρ i)
  rwa [ρ.symm_apply_apply] at h

/-- Composition for the corrected forward `actPad` convention.  If `e` canonicalizes
input labels, `perm` is the forward automorphism taking canonical coordinates into the
representative coordinates, and `ρ = e.trans perm`, then private-count vectors compose as
`input ↦ canonical` by `e.symm` followed by `canonical ↦ representative` by `perm.symm`. -/
theorem pullback_padding_of_forward_automorphism_witness {α : Type*}
    (e perm ρ : Fin 6 ≃ Fin 6) (hρ : ρ = e.trans perm)
    (inputPad canonicalPad repPad : Fin 6 → α)
    (hcanonical : padPullback inputPad e.symm = canonicalPad)
    (horbit : padPullback canonicalPad perm.symm = repPad) :
    padPullback inputPad ρ.symm = repPad := by
  subst ρ
  funext j
  have hc := congrFun hcanonical (perm.symm j)
  have ho := congrFun horbit j
  change inputPad ((e.trans perm).symm j) = repPad j
  rw [Equiv.symm_trans]
  change inputPad (e.symm (perm.symm j)) = repPad j
  change inputPad (e.symm (perm.symm j)) = canonicalPad (perm.symm j) at hc
  change canonicalPad (perm.symm j) = repPad j at ho
  exact hc.trans ho

/-- Pullback-native padding interface: this is the theorem shape to consume
`actPad`-style witnesses.  The design permutation remains forward input→canonical;
the padding vector is required only in its correct `ρ.symm` pullback orientation. -/
theorem exists_perm_transport_blocks_input_indexed_of_pullback
    (rep inp : Fin 6 → Finset (Fin 13))
    (hrep : ∀ i j : Fin 6, i ≠ j → (rep i ∩ rep j).card ≤ 1)
    (hinp : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (ρ : Fin 6 ≃ Fin 6)
    (hdesign : incTypes rep = (incTypes inp).image (Finset.map ρ.toEmbedding))
    (hpad : padPullback (fun i => (privateVertices inp i).card) ρ.symm =
      fun j => (privateVertices rep j).card) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ i : Fin 6,
      (rep (ρ i)).map σ.toEmbedding = inp i := by
  exact exists_perm_transport_blocks_input_indexed rep inp hrep hinp ρ hdesign
    (forward_private_count_of_pullback_witness rep inp ρ hpad)

#print axioms exists_perm_transport_blocks_forward
#print axioms exists_perm_transport_blocks_input_indexed
#print axioms exists_perm_transport_blocks_input_indexed_of_pullback
#print axioms pullback_padding_of_forward_automorphism_witness

end E19PBD6TransportRelabel
