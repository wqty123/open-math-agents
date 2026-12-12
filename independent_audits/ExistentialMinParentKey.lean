import ModPolyInvariantKeyClean
import SizeInterMaximality

open Finset
open ModPolyInvariantKey

namespace ExistentialMinParentKey

abbrev lineImage (e : Fin 13 ≃ Fin 13) (a : Finset (Fin 13)) : Finset (Fin 13) :=
  Finset.map e.toEmbedding a

def q (H : Finset (Finset (Fin 13))) (z : Finset (Fin 13)) : Nat :=
  (H.filter fun m => m ≠ z ∧ (m ∩ z).Nonempty).card

def M (H : Finset (Finset (Fin 13))) (x : Finset (Fin 13)) : Prop :=
  x ∈ H ∧ (∀ m ∈ H, m.card ≤ x.card) ∧
    ∀ m ∈ H, m.card = x.card → q H m ≤ q H x

theorem q_eq_interCount (H z) :
    q H z = SizeInterMaximality.interCount H z := by
  unfold q SizeInterMaximality.interCount SizeInterMaximality.Intersects
  exact (Finset.sum_boole (R := Nat) (fun m => m ≠ z ∧ (m ∩ z).Nonempty) H).symm

theorem M_iff_MaximalSI (H x) :
    M H x ↔ SizeInterMaximality.MaximalSI H x := by
  unfold M SizeInterMaximality.MaximalSI
  constructor
  · rintro ⟨hx,hs,ht⟩
    exact ⟨hx,hs,by
      intro m hm hc
      rw [← q_eq_interCount H m, ← q_eq_interCount H x]
      exact ht m hm hc⟩
  · rintro ⟨hx,hs,ht⟩
    exact ⟨hx,hs,by
      intro m hm hc
      rw [q_eq_interCount H m, q_eq_interCount H x]
      exact ht m hm hc⟩

theorem lineImage_injective (e : Fin 13 ≃ Fin 13) :
    Function.Injective (lineImage e) := by
  intro a b h
  unfold lineImage at h
  exact Finset.map_injective e.toEmbedding h

theorem map_inter_nonempty_iff (e : Fin 13 ≃ Fin 13) (a z : Finset (Fin 13)) :
    ((lineImage e a ∩ lineImage e z).Nonempty) ↔ (a ∩ z).Nonempty := by
  unfold lineImage
  rw [← Finset.map_inter]
  constructor
  · intro h
    rcases h with ⟨v,hv⟩
    rcases Finset.mem_map.mp hv with ⟨u,hu,rfl⟩
    exact ⟨u,hu⟩
  · intro h
    exact Finset.Nonempty.map h

theorem filter_image_lineImage (e : Fin 13 ≃ Fin 13)
    (H : Finset (Finset (Fin 13))) (z : Finset (Fin 13)) :
    ((imageFamily e H).filter fun a => a ≠ lineImage e z ∧ (a ∩ lineImage e z).Nonempty) =
      (H.filter fun a => a ≠ z ∧ (a ∩ z).Nonempty).image (lineImage e) := by
  ext a
  constructor
  · intro h
    have hm := (Finset.mem_filter.mp h).1
    have hp := (Finset.mem_filter.mp h).2
    rcases Finset.mem_image.mp hm with ⟨b,hb,rfl⟩
    have hbne : b ≠ z := by
      intro hbz
      apply hp.1
      rw [hbz]
    have hbint : (b ∩ z).Nonempty := (map_inter_nonempty_iff e b z).mp hp.2
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hbne, hbint⟩, rfl⟩
  · intro h
    rcases Finset.mem_image.mp h with ⟨b,hb,rfl⟩
    have hb1 := (Finset.mem_filter.mp hb).1
    have hb2 := (Finset.mem_filter.mp hb).2
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨b, hb1, rfl⟩
    · intro hbad
      exact hb2.1 ((lineImage_injective e) hbad)
    · exact (map_inter_nonempty_iff e b z).mpr hb2.2

theorem q_image (e : Fin 13 ≃ Fin 13) (H z) :
    q (imageFamily e H) (lineImage e z) = q H z := by
  unfold q
  rw [filter_image_lineImage]
  exact Finset.card_image_of_injective _ (lineImage_injective e)

theorem M_image (e : Fin 13 ≃ Fin 13) (H x) :
    M (imageFamily e H) (lineImage e x) ↔ M H x := by
  unfold M
  constructor
  · rintro ⟨hx,hs,ht⟩
    rcases Finset.mem_image.mp hx with ⟨x0,hx0,hxeq⟩
    have hxx : x0 = x := (lineImage_injective e) hxeq
    subst x0
    refine ⟨hx0, ?_, ?_⟩
    · intro m hm
      have hmi : lineImage e m ∈ imageFamily e H := Finset.mem_image.mpr ⟨m, hm, rfl⟩
      have hs' := hs (lineImage e m) hmi
      rwa [lineImage, Finset.card_map, lineImage, Finset.card_map] at hs'
    · intro m hm hc
      have hmi : lineImage e m ∈ imageFamily e H := Finset.mem_image.mpr ⟨m, hm, rfl⟩
      have hc' : (lineImage e m).card = (lineImage e x).card := by
        rw [lineImage, Finset.card_map, lineImage, Finset.card_map, hc]
      have ht' := ht (lineImage e m) hmi hc'
      rwa [q_image, q_image] at ht'
  · rintro ⟨hx,hs,ht⟩
    refine ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨b,hb,rfl⟩
      have hs' := hs b hb
      simpa [lineImage] using hs'
    · intro m hm hc
      rcases Finset.mem_image.mp hm with ⟨b,hb,rfl⟩
      have hcb : b.card = x.card := by
        have := hc
        simpa [lineImage] using this
      have ht' := ht b hb hcb
      change q (imageFamily e H) (lineImage e b) ≤ q (imageFamily e H) (lineImage e x)
      rw [q_image e H b, q_image e H x]
      exact ht'

theorem erase_imageFamily (e : Fin 13 ≃ Fin 13) (H x) :
    (imageFamily e H).erase (lineImage e x) = imageFamily e (H.erase x) := by
  unfold imageFamily lineImage
  exact (Finset.image_erase (Finset.map_injective e.toEmbedding) H x).symm

def MinPred (lo hi : Nat) (G : Finset (Finset (Fin 13))) : Prop :=
  ∃ x, M G x ∧ (∀ y, M G y → key (G.erase x) ≤ key (G.erase y)) ∧
    lo ≤ key (G.erase x) ∧ key (G.erase x) < hi

theorem key_erase_image (e : Fin 13 ≃ Fin 13) (G x) :
    key ((imageFamily e G).erase (lineImage e x)) = key (G.erase x) := by
  rw [erase_imageFamily]
  exact key_image e (G.erase x)

theorem minPred_of_image (e : Fin 13 ≃ Fin 13) (G lo hi) :
    MinPred lo hi (imageFamily e G) → MinPred lo hi G := by
  rintro ⟨x0,hx0min,huniv,hlo,hhi⟩
  have hx0mem : x0 ∈ imageFamily e G := hx0min.1
  rcases Finset.mem_image.mp hx0mem with ⟨x,hxG,hxeq⟩
  subst x0
  have hxmin : M G x := (M_image e G x).mp hx0min
  refine ⟨x, hxmin, ?_, ?_, ?_⟩
  · intro y hy
    have hyi : lineImage e y ∈ imageFamily e G := Finset.mem_image.mpr ⟨y, hy.1, rfl⟩
    have hymi : M (imageFamily e G) (lineImage e y) := (M_image e G y).mpr hy
    have hle := huniv (lineImage e y) hymi
    rw [key_erase_image, key_erase_image] at hle
    exact hle
  · rw [← key_erase_image e G x]
    exact hlo
  · rw [← key_erase_image e G x]
    exact hhi

theorem image_minPred (e : Fin 13 ≃ Fin 13) (G lo hi) :
    MinPred lo hi G → MinPred lo hi (imageFamily e G) := by
  rintro ⟨x,hxmin,huniv,hlo,hhi⟩
  refine ⟨lineImage e x, (M_image e G x).mpr hxmin, ?_, ?_, ?_⟩
  · intro y0 hy0
    have hy0mem : y0 ∈ imageFamily e G := hy0.1
    rcases Finset.mem_image.mp hy0mem with ⟨y,hyG,hyeq⟩
    subst y0
    have hy : M G y := (M_image e G y).mp hy0
    have hle := huniv y hy
    rw [← key_erase_image e G x, ← key_erase_image e G y] at hle
    exact hle
  · rw [key_erase_image]
    exact hlo
  · rw [key_erase_image]
    exact hhi

theorem minPred_image_iff (e : Fin 13 ≃ Fin 13) (G lo hi) :
    MinPred lo hi (imageFamily e G) ↔ MinPred lo hi G :=
  ⟨minPred_of_image e G lo hi, image_minPred e G lo hi⟩

theorem exists_minimal_maximal_witness (G : Finset (Finset (Fin 13))) (hn : G.Nonempty) :
    ∃ x, M G x ∧ ∀ y, M G y → key (G.erase x) ≤ key (G.erase y) := by
  classical
  obtain ⟨x0,hx0⟩ := SizeInterMaximality.exists_maximalSI G hn
  let S := G.filter fun x => M G x
  have hx0M : M G x0 := (M_iff_MaximalSI G x0).mpr hx0
  have hS : S.Nonempty := by
    refine ⟨x0, ?_⟩
    simp [S, hx0M, hx0M.1]
  obtain ⟨x,hxS,hmin⟩ := Finset.exists_min_image S (fun x => key (G.erase x)) hS
  have hxM : M G x := (Finset.mem_filter.mp hxS).2
  refine ⟨x,hxM,?_⟩
  intro y hy
  have hyS : y ∈ S := by
    simp [S, hy, hy.1]
  exact hmin y hyS

#print axioms exists_minimal_maximal_witness

#print axioms minPred_image_iff

end ExistentialMinParentKey
