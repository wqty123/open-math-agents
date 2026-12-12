import MinParentKeyInvarianceTest

open Finset
open SizeInterMaximality
open ModPolyInvariantKey
open MinParentKeyInvarianceTest

namespace MinParentConditionalCoverageGlue

abbrev Fam := Finset (Finset (Fin 13))

def endpointQ (H : Fam) (z : Finset (Fin 13)) : Nat :=
  (H.filter fun m => m ≠ z ∧ (m ∩ z).Nonempty).card

theorem endpointQ_eq_interCount (H : Fam) (z : Finset (Fin 13)) :
    endpointQ H z = interCount H z := by
  unfold endpointQ interCount Intersects
  rw [Finset.sum_boole (fun m => m ≠ z ∧ (m ∩ z).Nonempty) H]
  simp

def EndpointM (H : Fam) (x : Finset (Fin 13)) : Prop :=
  x ∈ H ∧ (∀ m ∈ H, m.card ≤ x.card) ∧
    ∀ m ∈ H, m.card = x.card → endpointQ H m ≤ endpointQ H x

theorem endpointM_iff_maximalSI (H : Fam) (x : Finset (Fin 13)) :
    EndpointM H x ↔ MaximalSI H x := by
  unfold EndpointM MaximalSI
  constructor
  · rintro ⟨hx,hsz,hcnt⟩
    refine ⟨hx,hsz,?_⟩
    intro m hm hc
    have z := hcnt m hm hc
    rw [endpointQ_eq_interCount, endpointQ_eq_interCount] at z
    exact z
  · rintro ⟨hx,hsz,hcnt⟩
    refine ⟨hx,hsz,?_⟩
    intro m hm hc
    have z := hcnt m hm hc
    rw [endpointQ_eq_interCount, endpointQ_eq_interCount]
    exact z

def KeyRouted (lo hi : Nat) (G : Fam) : Prop :=
  ∃ x, MinParentWitness key3 G x ∧
    lo ≤ key3 (G.erase x) ∧ key3 (G.erase x) < hi

def DenseEnumComplete (target : Nat → Fam) : Prop :=
  ∀ G : Fam,
    ((∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5) ∧
      (∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a ∩ b).card ≤ 1) ∧
      (∑ a ∈ G, (a.card.choose 2 - 1)) ≤ 23) →
    (6 ≤ G.card ∧ G.card ≤ 11 ∧ ((G.biUnion id).card = 12 ∨ (G.biUnion id).card = 13)) →
    ∃ i, ∃ e : Fin 13 ≃ Fin 13, G = imageFamily e (target i)

theorem imageFamily_symm_image (e : Fin 13 ≃ Fin 13) (F : Fam) :
    imageFamily e.symm (imageFamily e F) = F := by
  ext a
  constructor
  · intro ha
    rcases mem_imageFamily.mp ha with ⟨b,hb,hab⟩
    rcases mem_imageFamily.mp hb with ⟨c,hc,hbc⟩
    subst hab
    subst hbc
    have hmap : (c.map e.toEmbedding).map e.symm.toEmbedding = c := by
      ext v
      simp
    rw [hmap]
    exact hc
  · intro ha
    refine mem_imageFamily.mpr ⟨a.map e.toEmbedding, mem_imageFamily.mpr ⟨a,ha,rfl⟩, ?_⟩
    ext v
    simp

theorem keyRouted_image (e : Fin 13 ≃ Fin 13) {G : Fam} {lo hi : Nat}
    (h : KeyRouted lo hi G) : KeyRouted lo hi (imageFamily e G) := by
  rcases h with ⟨x,hw,hlo,hhi⟩
  refine ⟨x.map e.toEmbedding, minParentWitness_key3_image e G x hw, ?_, ?_⟩
  · rw [← imageFamily_erase e G x, key3_image]
    exact hlo
  · rw [← imageFamily_erase e G x, key3_image]
    exact hhi

theorem keyRouted_of_image_eq (e : Fin 13 ≃ Fin 13) {G F : Fam} {lo hi : Nat}
    (hG : G = imageFamily e F) (h : KeyRouted lo hi G) : KeyRouted lo hi F := by
  have hF : F = imageFamily e.symm G := by
    rw [hG]
    exact (imageFamily_symm_image e F).symm
  rw [hF]
  exact keyRouted_image e.symm h

/-- Conditional leaf coverage: global dense enumeration completeness plus a finite
key-routing alignment fact for this leaf imply the exact leaf coverage conclusion. -/
theorem coverage_of_denseEnumComplete_and_alignment
    (lo hi : Nat) (target : Nat → Fam) (catalog : Finset Fam)
    (hcomplete : DenseEnumComplete target)
    (halign : ∀ i, KeyRouted lo hi (target i) → target i ∈ catalog)
    {G : Fam}
    (hV : (∀ a ∈ G, 3 ≤ a.card ∧ a.card ≤ 5) ∧
      (∀ a ∈ G, ∀ b ∈ G, a ≠ b → (a ∩ b).card ≤ 1) ∧
      (∑ a ∈ G, (a.card.choose 2 - 1)) ≤ 23)
    (hD : 6 ≤ G.card ∧ G.card ≤ 11 ∧ ((G.biUnion id).card = 12 ∨ (G.biUnion id).card = 13))
    (hkey : KeyRouted lo hi G) :
    ∃ F ∈ catalog, ∃ e : Fin 13 ≃ Fin 13, G = imageFamily e F := by
  rcases hcomplete G hV hD with ⟨i,e,hge⟩
  have hkeyi : KeyRouted lo hi (target i) := keyRouted_of_image_eq e hge hkey
  exact ⟨target i, halign i hkeyi, e, hge⟩

#print axioms endpointM_iff_maximalSI
#print axioms keyRouted_image
#print axioms coverage_of_denseEnumComplete_and_alignment

end MinParentConditionalCoverageGlue
