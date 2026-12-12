import ModPolyInvariantKeyClean
import E19m.SizeInterMaximality

open Finset
open SizeInterMaximality
open ModPolyInvariantKey

namespace MinParentKeyInvarianceTest

abbrev Fam := Finset (Finset (Fin 13))

abbrev pmap (e : Fin 13 ≃ Fin 13) (a : Finset (Fin 13)) : Finset (Fin 13) :=
  a.map e.toEmbedding

theorem mem_pmap_iff (e : Fin 13 ≃ Fin 13) (a : Finset (Fin 13)) (v : Fin 13) :
    e v ∈ pmap e a ↔ v ∈ a := by
  simp [pmap]

theorem pmap_injective (e : Fin 13 ≃ Fin 13) :
    Function.Injective (pmap e) := by
  intro a b h
  exact Finset.map_injective e.toEmbedding h

theorem pmap_inter_nonempty_iff (e : Fin 13 ≃ Fin 13) (a b : Finset (Fin 13)) :
    (pmap e a ∩ pmap e b).Nonempty ↔ (a ∩ b).Nonempty := by
  constructor
  · rintro ⟨v,hv⟩
    rw [Finset.mem_inter] at hv
    have hv1 := hv.1
    have hv2 := hv.2
    rw [Finset.mem_map] at hv1 hv2
    rcases hv1 with ⟨x,hxa,hxv⟩
    rcases hv2 with ⟨y,hyb,hyv⟩
    have hxy : x = y := e.injective (hxv.trans hyv.symm)
    exact ⟨x, Finset.mem_inter.mpr ⟨hxa, hxy ▸ hyb⟩⟩
  · rintro ⟨v,hv⟩
    exact ⟨e v, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨v,(Finset.mem_inter.mp hv).1,rfl⟩,
      Finset.mem_map.mpr ⟨v,(Finset.mem_inter.mp hv).2,rfl⟩⟩⟩

theorem imageFamily_erase (e : Fin 13 ≃ Fin 13) (G : Fam) (x : Finset (Fin 13)) :
    imageFamily e (G.erase x) = (imageFamily e G).erase (pmap e x) := by
  ext a
  constructor
  · intro ha
    rcases Finset.mem_image.mp ha with ⟨b,hb,rfl⟩
    have hbG : b ∈ G := (Finset.mem_erase.mp hb).2
    have hbx : b ≠ x := (Finset.mem_erase.mp hb).1
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨b,hbG,rfl⟩⟩
    intro hbad
    exact hbx (pmap_injective e hbad)
  · intro ha
    have haG : a ∈ imageFamily e G := (Finset.mem_erase.mp ha).2
    have hax : a ≠ pmap e x := (Finset.mem_erase.mp ha).1
    rcases Finset.mem_image.mp haG with ⟨b,hb,rfl⟩
    have hbx : b ≠ x := by
      intro h
      exact hax (congrArg (pmap e) h)
    exact Finset.mem_image.mpr ⟨b,Finset.mem_erase.mpr ⟨hbx,hb⟩,rfl⟩

theorem interCount_image (e : Fin 13 ≃ Fin 13) (H : Fam) (x : Finset (Fin 13)) :
    interCount (imageFamily e H) (pmap e x) = interCount H x := by
  unfold interCount imageFamily pmap Intersects
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro U hU
    have hne : (U.map e.toEmbedding ≠ x.map e.toEmbedding) ↔ U ≠ x := by
      constructor
      · intro hne hEq
        exact hne (by rw [hEq])
      · intro hne hEq
        exact hne (Finset.map_injective e.toEmbedding hEq)
    have hmeet := pmap_inter_nonempty_iff e U x
    by_cases hcond : U ≠ x ∧ (U ∩ x).Nonempty
    · have hcond' : U.map e.toEmbedding ≠ x.map e.toEmbedding ∧
          ((U.map e.toEmbedding) ∩ (x.map e.toEmbedding)).Nonempty := by
        exact ⟨hne.mpr hcond.1, hmeet.mpr hcond.2⟩
      rw [if_pos hcond', if_pos hcond]
    · have hcond' : ¬(U.map e.toEmbedding ≠ x.map e.toEmbedding ∧
          ((U.map e.toEmbedding) ∩ (x.map e.toEmbedding)).Nonempty) := by
        intro hc
        exact hcond ⟨hne.mp hc.1, hmeet.mp hc.2⟩
      rw [if_neg hcond', if_neg hcond]
  · intro a _ha b _hb h
    exact Finset.map_injective e.toEmbedding h

theorem maximalSI_image (e : Fin 13 ≃ Fin 13) (G : Fam) (x : Finset (Fin 13)) :
    MaximalSI (imageFamily e G) (pmap e x) ↔ MaximalSI G x := by
  constructor
  · rintro ⟨hxH,hsz,hcnt⟩
    have hx0 : x ∈ G := by
      have hxH' := hxH
      rw [imageFamily] at hxH'
      rcases Finset.mem_image.mp hxH' with ⟨x0,hx0,hxmap⟩
      have : x0 = x := pmap_injective e hxmap
      exact this ▸ hx0
    refine ⟨hx0, ?_, ?_⟩
    · intro m hm
      have hmimg : pmap e m ∈ imageFamily e G := Finset.mem_image.mpr ⟨m,hm,rfl⟩
      have hle := hsz (pmap e m) hmimg
      have hmc : (pmap e m).card = m.card := by
        rw [pmap, Finset.card_map]
      have hxc : (pmap e x).card = x.card := by
        rw [pmap, Finset.card_map]
      rw [hmc, hxc] at hle
      exact hle
    · intro m hm hcard
      have hmimg : pmap e m ∈ imageFamily e G := Finset.mem_image.mpr ⟨m,hm,rfl⟩
      have hcardimg : (pmap e m).card = (pmap e x).card := by
        rw [pmap,pmap,Finset.card_map,Finset.card_map]
        exact hcard
      have hle := hcnt (pmap e m) hmimg hcardimg
      rw [interCount_image, interCount_image] at hle
      exact hle
  · rintro ⟨hxH,hsz,hcnt⟩
    refine ⟨Finset.mem_image.mpr ⟨x,hxH,rfl⟩, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨m0,hm0,rfl⟩
      have hle := hsz m0 hm0
      have hmc : (pmap e m0).card = m0.card := by
        rw [pmap, Finset.card_map]
      have hxc : (pmap e x).card = x.card := by
        rw [pmap, Finset.card_map]
      rw [hmc, hxc]
      exact hle
    · intro m hm hcard
      rcases Finset.mem_image.mp hm with ⟨m0,hm0,rfl⟩
      have hcard0 : m0.card = x.card := by
        have hmc : (pmap e m0).card = m0.card := by
          rw [pmap, Finset.card_map]
        have hxc : (pmap e x).card = x.card := by
          rw [pmap, Finset.card_map]
        rw [hmc, hxc] at hcard
        exact hcard
      have hle := hcnt m0 hm0 hcard0
      rw [interCount_image, interCount_image]
      exact hle

def MinParentWitness (key : Fam → Nat) (G : Fam) (x : Finset (Fin 13)) : Prop :=
  MaximalSI G x ∧ ∀ y, MaximalSI G y → key (G.erase x) ≤ key (G.erase y)

theorem minParentWitness_image_of_invariant
    (key0 : Fam → Nat)
    (hkey0 : ∀ (e : Fin 13 ≃ Fin 13) (B : Fam), key0 (imageFamily e B) = key0 B)
    (e : Fin 13 ≃ Fin 13) (G : Fam) (x : Finset (Fin 13)) :
    MinParentWitness key0 G x →
      MinParentWitness key0 (imageFamily e G) (pmap e x) := by
  rintro ⟨hmax,hmin⟩
  constructor
  · exact (maximalSI_image e G x).mpr hmax
  · intro y hy
    have hy0mem : y ∈ imageFamily e G := hy.1
    rcases Finset.mem_image.mp hy0mem with ⟨y0,hy0,rfl⟩
    have hy0max : MaximalSI G y0 := (maximalSI_image e G y0).mp hy
    have hle := hmin y0 hy0max
    rw [← imageFamily_erase e G x, ← imageFamily_erase e G y0]
    rw [hkey0, hkey0]
    exact hle

theorem minParentWitness_key3_image (e : Fin 13 ≃ Fin 13) (G : Fam) (x : Finset (Fin 13)) :
    MinParentWitness key3 G x →
      MinParentWitness key3 (imageFamily e G) (pmap e x) := by
  exact minParentWitness_image_of_invariant key3
    (fun e B => key3_image e B) e G x

theorem exists_minParentWitness (key0 : Fam → Nat) (G : Fam) (hne : G.Nonempty) :
    ∃ x, MinParentWitness key0 G x := by
  classical
  rcases exists_maximalSI G hne with ⟨x0,hx0⟩
  let S := G.filter fun x => MaximalSI G x
  have hS : S.Nonempty := by
    refine ⟨x0,?_⟩
    exact Finset.mem_filter.mpr ⟨hx0.1,hx0⟩
  rcases Finset.exists_min_image S (fun x => key0 (G.erase x)) hS with ⟨x,hxS,hminS⟩
  have hxmax : MaximalSI G x := (Finset.mem_filter.mp hxS).2
  refine ⟨x,hxmax,?_⟩
  intro y hymax
  have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hymax.1,hymax⟩
  exact hminS y hyS

#print axioms maximalSI_image
#print axioms minParentWitness_key3_image
#print axioms exists_minParentWitness

end MinParentKeyInvarianceTest
