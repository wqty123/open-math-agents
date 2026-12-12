import OrbitClosureAdapter
import L3EndpointAdapters

/-!
Orbit transport for the endpoint coloring predicate.
-/

namespace L3ColoringOrbitAdapter

open E19Sat L3EndpointAdapters OrbitClosureAdapter

abbrev Fam13 := Finset (Finset (Fin 13))

theorem map_map_symm_eq_id2 (e : Fin 13 ≃ Fin 13) (x : Finset (Fin 13)) :
    (x.map e.symm.toEmbedding).map e.toEmbedding = x := by
  have h := map_symm_map_eq_id e.symm x
  simpa using h


/-- Uncovered implicit pairs in the exact shape used by endpoint v1.1. -/
def implicitPairs (F : Fam13) : Finset (Finset (Fin 13)) :=
  (Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a

/-- Big lines together with all uncovered implicit pairs. -/
def colorObjects (F : Fam13) : Finset (Finset (Fin 13)) :=
  F ∪ implicitPairs F

/-- Exact endpoint coloring predicate. -/
def ProperColoring13 (F : Fam13) : Prop :=
  ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
    A ∈ colorObjects F →
    B ∈ colorObjects F →
    A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

theorem mem_implicitPairs_map_symm_iff (π : Fin 13 ≃ Fin 13)
    {R : Fam13} {A : Finset (Fin 13)} :
    A.map π.symm.toEmbedding ∈ implicitPairs R ↔
      A ∈ implicitPairs (img π R) := by
  constructor
  · intro h
    rw [implicitPairs, Finset.mem_filter, Finset.mem_powersetCard] at h
    rw [implicitPairs, Finset.mem_filter, Finset.mem_powersetCard]
    have hcard : A.card = 2 := by
      have hc := h.1.2
      rw [Finset.card_map] at hc
      exact hc
    refine ⟨⟨Finset.subset_univ A, hcard⟩, ?_⟩
    intro a ha hsub
    simp [img] at ha
    rcases ha with ⟨r, hr, rfl⟩
    have hm : A.map π.symm.toEmbedding ⊆ r := by
      have hm0 := (Finset.map_subset_map (f := π.symm.toEmbedding)
        (s₁ := A) (s₂ := r.map π.toEmbedding)).mpr hsub
      rw [map_symm_map_eq_id π r] at hm0
      exact hm0
    exact h.2 r hr hm
  · intro h
    rw [implicitPairs, Finset.mem_filter, Finset.mem_powersetCard] at h
    rw [implicitPairs, Finset.mem_filter, Finset.mem_powersetCard]
    have hcard : (A.map π.symm.toEmbedding).card = 2 := by
      rw [Finset.card_map]
      exact h.1.2
    refine ⟨⟨Finset.subset_univ _, hcard⟩, ?_⟩
    intro r hr hsub
    have hm : A ⊆ r.map π.toEmbedding := by
      have hm0 := (Finset.map_subset_map (f := π.toEmbedding)
        (s₁ := A.map π.symm.toEmbedding) (s₂ := r)).mpr hsub
      rw [map_map_symm_eq_id2 π A] at hm0
      exact hm0
    have hamem : r.map π.toEmbedding ∈ img π R := by
      unfold img
      rw [Finset.mem_image]
      exact ⟨r, hr, rfl⟩
    exact h.2 _ hamem hm

theorem mem_colorObjects_map_symm_iff (π : Fin 13 ≃ Fin 13)
    {R : Fam13} {A : Finset (Fin 13)} :
    A.map π.symm.toEmbedding ∈ colorObjects R ↔
      A ∈ colorObjects (img π R) := by
  unfold colorObjects
  simp only [Finset.mem_union]
  constructor
  · intro h
    rcases h with hbig | hpair
    · refine Or.inl ?_
      unfold img
      rw [Finset.mem_image]
      refine ⟨A.map π.symm.toEmbedding, hbig, ?_⟩
      exact map_map_symm_eq_id2 π A
    · exact Or.inr ((mem_implicitPairs_map_symm_iff π).mp hpair)
  · intro h
    rcases h with hbig | hpair
    · rw [Finset.mem_image] at hbig
      rcases hbig with ⟨r, hr, hrA⟩
      refine Or.inl ?_
      have hreq : A.map π.symm.toEmbedding = r := by
        rw [← hrA]
        exact map_symm_map_eq_id π r
      rw [hreq]
      exact hr
    · exact Or.inr ((mem_implicitPairs_map_symm_iff π).mpr hpair)

/-- Proper colorings transport forward along a vertex permutation. -/
theorem properColoring13_img {R : Fam13} (π : Fin 13 ≃ Fin 13)
    (h : ProperColoring13 R) : ProperColoring13 (img π R) := by
  rcases h with ⟨c0, hc0⟩
  refine ⟨fun A => c0 (A.map π.symm.toEmbedding), ?_⟩
  intro A B hA hB hne hinter
  have hA0 : A.map π.symm.toEmbedding ∈ colorObjects R :=
    (mem_colorObjects_map_symm_iff π).mpr hA
  have hB0 : B.map π.symm.toEmbedding ∈ colorObjects R :=
    (mem_colorObjects_map_symm_iff π).mpr hB
  have hne0 : A.map π.symm.toEmbedding ≠ B.map π.symm.toEmbedding := by
    intro heq
    apply hne
    have hmap := congrArg (fun z => z.map π.toEmbedding) heq
    rw [map_map_symm_eq_id2 π A, map_map_symm_eq_id2 π B] at hmap
    exact hmap
  have hinter0 : (A.map π.symm.toEmbedding ∩ B.map π.symm.toEmbedding).Nonempty := by
    rw [← Finset.map_inter]
    exact hinter.map
  exact hc0 _ _ hA0 hB0 hne0 hinter0

/-- Representative-level colorings lift to every member of the finite orbit closure. -/
theorem properColoring13_orbitClosure
    {C0 : Finset Fam13}
    (hcolor0 : ∀ R ∈ C0, ProperColoring13 R)
    {F : Fam13} (hF : F ∈ orbitClosure C0) :
    ProperColoring13 F := by
  rw [mem_orbitClosure] at hF
  rcases hF with ⟨π, R, hR, himg⟩
  rw [← himg]
  exact properColoring13_img π (hcolor0 R hR)

#print axioms mem_implicitPairs_map_symm_iff
#print axioms properColoring13_img
#print axioms properColoring13_orbitClosure


theorem card_img (e : Fin 13 ≃ Fin 13) (F : Fam13) :
    (img e F).card = F.card := by
  unfold img
  exact Finset.card_image_of_injective F (Finset.map_injective e.toEmbedding)

theorem card_biUnion_img (e : Fin 13 ≃ Fin 13) (F : Fam13) :
    ((img e F).biUnion id).card = (F.biUnion id).card := by
  have hset : (img e F).biUnion id = (F.biUnion id).map e.toEmbedding := by
    ext x
    simp only [img, Finset.mem_biUnion, Finset.mem_image, id, Finset.mem_map]
    constructor
    · rintro ⟨A, ⟨U, hU, rfl⟩, hx⟩
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact ⟨y, ⟨U, hU, hy⟩, rfl⟩
    · rintro ⟨y, ⟨U, hU, hy⟩, rfl⟩
      exact ⟨U.map e.toEmbedding, ⟨U, hU, rfl⟩, Finset.mem_map_of_mem _ hy⟩
  rw [hset, Finset.card_map]

/-- Dense representative-level colorings lift to dense members of the orbit closure.
Non-dense scan catalog members need not carry coloring certificates. -/
theorem properColoring13_orbitClosure_of_dense
    {C0 : Finset Fam13}
    (hcolor0 : ∀ R ∈ C0, 6 ≤ R.card → R.card ≤ 11 →
      (R.biUnion id).card = 12 → ProperColoring13 R)
    {F : Fam13} (hF : F ∈ orbitClosure C0)
    (h6 : 6 ≤ F.card) (h11 : F.card ≤ 11)
    (hsupport : (F.biUnion id).card = 12) :
    ProperColoring13 F := by
  rw [mem_orbitClosure] at hF
  rcases hF with ⟨π, R, hR, himg⟩
  have hcardR : R.card = F.card := by
    rw [← himg, card_img]
  have hsuppR : (R.biUnion id).card = 12 := by
    have hs := congrArg Finset.card (congrArg (Finset.biUnion · id) himg)
    rw [card_biUnion_img] at hs
    omega
  have hR6 : 6 ≤ R.card := by omega
  have hR11 : R.card ≤ 11 := by omega
  rw [← himg]
  exact properColoring13_img π (hcolor0 R hR hR6 hR11 hsuppR)

#print axioms card_img
#print axioms card_biUnion_img
#print axioms properColoring13_orbitClosure_of_dense

end L3ColoringOrbitAdapter
