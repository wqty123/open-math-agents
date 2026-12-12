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


theorem minParentWitness_key_unique {G : Fam} {x y : Finset (Fin 13)}
    (hx : MinParentWitness key3 G x) (hy : MinParentWitness key3 G y) :
    key3 (G.erase x) = key3 (G.erase y) := by
  exact le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

theorem keyRouted_key_unique {lo hi lo' hi' : Nat} {G : Fam}
    (h : KeyRouted lo hi G) (h' : KeyRouted lo' hi' G) :
    ∃ x, MinParentWitness key3 G x ∧
      lo ≤ key3 (G.erase x) ∧ key3 (G.erase x) < hi ∧
      lo' ≤ key3 (G.erase x) ∧ key3 (G.erase x) < hi' := by
  rcases h with ⟨x,hx,hlo,hhi⟩
  rcases h' with ⟨y,hy,hlo',hhi'⟩
  have hxy : key3 (G.erase x) = key3 (G.erase y) :=
    minParentWitness_key_unique hx hy
  exact ⟨x,hx,hlo,hhi,by rwa [hxy],by rwa [hxy]⟩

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

/-- Exact coloring conjunct shape used by the reduction leaf endpoints. -/
def EndpointColorable (F : Fam) : Prop :=
  ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
    A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
    B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
    A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

/-- Scan-oracle projection exported for one key-routed shard. -/
def ShardComplete (V D : Fam → Prop) (catalog : Finset Fam) (lo hi : Nat) : Prop :=
  ∀ G : Fam, V G → D G → KeyRouted lo hi G →
    ∃ F ∈ catalog, ∃ e : Fin 13 ≃ Fin 13, G = imageFamily e F

/-- Exact minparent witness antecedent shape used by leaf endpoint coverage. -/
def EndpointKeyWitness (lo hi : Nat) (G : Fam) : Prop :=
  ∃ x, EndpointM G x ∧ (∀ y, EndpointM G y → key3 (G.erase x) ≤ key3 (G.erase y)) ∧
    lo ≤ key3 (G.erase x) ∧ key3 (G.erase x) < hi

/-- Generic unconditional leaf endpoint shape, parameterized only by the valid/dense
predicates so this file stays independent of the exact reduction predicate names. -/
def LeafEndpointGen (V D : Fam → Prop) (lo hi : Nat) : Prop :=
  ∃ T : Finset Fam,
    (∀ F ∈ T, V F ∧ D F) ∧
    (∀ F ∈ T, EndpointColorable F) ∧
    (∀ G : Fam, V G → D G → EndpointKeyWitness lo hi G →
      ∃ F ∈ T, ∃ e : Fin 13 ≃ Fin 13, G = imageFamily e F)

theorem endpointKeyWitness_iff_keyRouted (lo hi : Nat) (G : Fam) :
    EndpointKeyWitness lo hi G ↔ KeyRouted lo hi G := by
  constructor
  · rintro ⟨x,hx,hmin,hlo,hhi⟩
    refine ⟨x,⟨(endpointM_iff_maximalSI G x).mp hx,?_⟩,hlo,hhi⟩
    intro y hy
    exact hmin y ((endpointM_iff_maximalSI G y).mpr hy)
  · rintro ⟨x,hx,hlo,hhi⟩
    refine ⟨x,(endpointM_iff_maximalSI G x).mpr hx.1,?_,hlo,hhi⟩
    intro y hy
    exact hx.2 y ((endpointM_iff_maximalSI G y).mp hy)

/-- Join the scan-oracle shard coverage fact with the coloring leaf's finite catalog
member facts.  No key computation or scan evidence is duplicated in the coloring leaf. -/
theorem leafEndpointGen_of_shardComplete
    {V D : Fam → Prop} {catalog : Finset Fam} {lo hi : Nat}
    (hcomplete : ShardComplete V D catalog lo hi)
    (hmembers : ∀ F ∈ catalog, V F ∧ D F)
    (hcolored : ∀ F ∈ catalog, EndpointColorable F) :
    LeafEndpointGen V D lo hi := by
  refine ⟨catalog,hmembers,hcolored,?_⟩
  intro G hV hD hkey
  exact hcomplete G hV hD ((endpointKeyWitness_iff_keyRouted lo hi G).mp hkey)

#print axioms endpointKeyWitness_iff_keyRouted
#print axioms leafEndpointGen_of_shardComplete

#print axioms endpointM_iff_maximalSI
#print axioms keyRouted_image
#print axioms keyRouted_key_unique
#print axioms coverage_of_denseEnumComplete_and_alignment

end MinParentConditionalCoverageGlue
