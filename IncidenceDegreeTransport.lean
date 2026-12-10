import Mathlib

/-!
Lightweight transport of incidence degrees across a relabeling of the six block labels.
This is the cardinality interface between the PBD census output and padding-degree vectors.
-/

namespace E19IncidenceDegreeTransport

open Finset

abbrev img (e : Fin 6 ≃ Fin 6) (W : Finset (Finset (Fin 6))) : Finset (Finset (Fin 6)) :=
  W.image (Finset.map e.toEmbedding)

theorem image_filter_mem (e : Fin 6 ≃ Fin 6) (W : Finset (Finset (Fin 6))) (i : Fin 6) :
    (W.filter fun q => i ∈ q).image (Finset.map e.toEmbedding)
      = (img e W).filter fun q => e i ∈ q := by
  ext x
  constructor
  · intro hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hqW : q ∈ W := (Finset.mem_filter.mp hq).1
    have hiq : i ∈ q := (Finset.mem_filter.mp hq).2
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_image.mpr ⟨q, hqW, rfl⟩
    · exact Finset.mem_map.mpr ⟨i, hiq, rfl⟩
  · intro hx
    obtain ⟨hximg, hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨q, hqW, rfl⟩ := Finset.mem_image.mp hximg
    have hiq : i ∈ q := by
      have hmem := Finset.mem_map.mp hxi
      obtain ⟨j, hj, hji⟩ := hmem
      have hji2 : j = i := e.injective hji
      exact hji2 ▸ hj
    apply Finset.mem_image.mpr
    refine ⟨q, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨hqW, hiq⟩

theorem card_incident_image (e : Fin 6 ≃ Fin 6) (W : Finset (Finset (Fin 6))) (i : Fin 6) :
    ((W.filter fun q => i ∈ q).image (Finset.map e.toEmbedding)).card
      = ((img e W).filter fun q => e i ∈ q).card := by
  rw [image_filter_mem]

theorem card_incident_eq_image_filter (e : Fin 6 ≃ Fin 6) (W : Finset (Finset (Fin 6))) (i : Fin 6) :
    (W.filter fun q => i ∈ q).card
      = ((img e W).filter fun q => e i ∈ q).card := by
  rw [← card_incident_image]
  symm
  exact Finset.card_image_of_injOn (Finset.map_injective _).injOn

end E19IncidenceDegreeTransport
