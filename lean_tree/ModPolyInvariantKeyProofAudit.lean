import Mathlib
import ModPolyInvariantKey

namespace ModPolyInvariantKey

def imageFamily (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  B.image (Finset.map e.toEmbedding)

theorem mem_imageFamily {e : Fin 13 ≃ Fin 13} {B : Finset (Finset (Fin 13))} {a : Finset (Fin 13)} :
    a ∈ imageFamily e B ↔ ∃ b ∈ B, Finset.map e.toEmbedding b = a := by
  simp [imageFamily]

theorem vertex_mem_map_iff (e : Fin 13 ≃ Fin 13) (a : Finset (Fin 13)) (v : Fin 13) :
    e v ∈ Finset.map e.toEmbedding a ↔ v ∈ a := by
  simp [Finset.mem_map]

theorem incident_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) (v : Fin 13) :
    incident (imageFamily e B) (e v) = (incident B v).image (Finset.map e.toEmbedding) := by
  ext a
  constructor
  · intro h
    have hmem := (Finset.mem_filter.mp h).1
    have hv := (Finset.mem_filter.mp h).2
    rcases Finset.mem_image.mp hmem with ⟨b, hb, rfl⟩
    have hvb : v ∈ b := (vertex_mem_map_iff e b v).mp hv
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hvb⟩, rfl⟩
  · intro h
    rcases Finset.mem_image.mp h with ⟨b, hb, rfl⟩
    have hbb := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨b, hbb.1, rfl⟩
    · exact (vertex_mem_map_iff e b v).mpr hbb.2

theorem filter_card_image_map (e : Fin 13 ≃ Fin 13) (s : Finset (Finset (Fin 13))) (n : Nat) :
    ((s.image (Finset.map e.toEmbedding)).filter fun a => a.card = n) =
      (s.filter fun a => a.card = n).image (Finset.map e.toEmbedding) := by
  ext a
  constructor
  · intro h
    have hm := (Finset.mem_filter.mp h).1
    have hc := (Finset.mem_filter.mp h).2
    rcases Finset.mem_image.mp hm with ⟨b, hb, rfl⟩
    have hcb : b.card = n := by
      have hmcard : (Finset.map e.toEmbedding b).card = b.card := Finset.card_map _
      rw [hmcard] at hc
      exact hc
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hcb⟩, rfl⟩
  · intro h
    rcases Finset.mem_image.mp h with ⟨b, hb, rfl⟩
    have hbb := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨b, hbb.1, rfl⟩
    · rw [Finset.card_map]
      exact hbb.2

theorem countIncidentCard_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) (v : Fin 13) (n : Nat) :
    countIncidentCard (imageFamily e B) (e v) n = countIncidentCard B v n := by
  rw [countIncidentCard, incident_image, filter_card_image_map]
  exact Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)

theorem vertexColor0_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) (v : Fin 13) :
    vertexColor0 (imageFamily e B) (e v) = vertexColor0 B v := by
  rw [vertexColor0, vertexColor0]
  rw [incident_image]
  have hcard : ((incident B v).image (Finset.map e.toEmbedding)).card = (incident B v).card := by
    exact Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)
  rw [hcard, countIncidentCard_image, countIncidentCard_image, countIncidentCard_image]

theorem edgeColor0_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) (a : Finset (Fin 13)) :
    edgeColor0 (imageFamily e B) (Finset.map e.toEmbedding a) = edgeColor0 B a := by
  simp [edgeColor0]

theorem vertexStep_image
    (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13)))
    (vc : Fin 13 → Nat) (vc' : Fin 13 → Nat)
    (ec ec' : Finset (Fin 13) → Nat)
    (hvc : ∀ v, vc' (e v) = vc v)
    (hec : ∀ a, ec' (Finset.map e.toEmbedding a) = ec a)
    (v : Fin 13) :
    vertexStep vc' ec' (imageFamily e B) (e v) = vertexStep vc ec B v := by
  rw [vertexStep, vertexStep, hvc v, incident_image]
  rw [Finset.sum_image]
  · have hsum : (incident B v).sum (fun a => vertexPoly (ec' (Finset.map e.toEmbedding a))) =
        (incident B v).sum fun a => vertexPoly (ec a) := by
      apply Finset.sum_congr rfl
      intro a _ha
      rw [hec a]
    rw [hsum]
  · intro a _ha b _hb hab
    exact (Finset.map_injective e.toEmbedding) hab

theorem edgeStep_image
    (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13)))
    (vc : Fin 13 → Nat) (vc' : Fin 13 → Nat)
    (ec ec' : Finset (Fin 13) → Nat)
    (hvc : ∀ v, vc' (e v) = vc v)
    (hec : ∀ a, ec' (Finset.map e.toEmbedding a) = ec a)
    (a : Finset (Fin 13)) :
    edgeStep vc' ec' (imageFamily e B) (Finset.map e.toEmbedding a) = edgeStep vc ec B a := by
  rw [edgeStep, edgeStep, hec a, Finset.sum_map]
  have hsum : a.sum (fun v => edgePoly (vc' (e.toEmbedding v))) = a.sum fun v => edgePoly (vc v) := by
    apply Finset.sum_congr rfl
    intro v _hv
    exact congrArg edgePoly (hvc v)
  rw [hsum]

theorem vertexColor1_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) (v : Fin 13) :
    vertexColor1 (imageFamily e B) (e v) = vertexColor1 B v := by
  rw [vertexColor1, vertexColor1]
  exact vertexStep_image e B (vertexColor0 B) (vertexColor0 (imageFamily e B))
    (edgeColor0 B) (edgeColor0 (imageFamily e B))
    (fun v => vertexColor0_image e B v) (fun a => edgeColor0_image e B a) v

theorem edgeColor1_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) (a : Finset (Fin 13)) :
    edgeColor1 (imageFamily e B) (Finset.map e.toEmbedding a) = edgeColor1 B a := by
  rw [edgeColor1, edgeColor1]
  exact edgeStep_image e B (vertexColor0 B) (vertexColor0 (imageFamily e B))
    (edgeColor0 B) (edgeColor0 (imageFamily e B))
    (fun v => vertexColor0_image e B v) (fun a => edgeColor0_image e B a) a

theorem vertexColor2_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) (v : Fin 13) :
    vertexColor2 (imageFamily e B) (e v) = vertexColor2 B v := by
  rw [vertexColor2, vertexColor2]
  exact vertexStep_image e B (vertexColor1 B) (vertexColor1 (imageFamily e B))
    (edgeColor1 B) (edgeColor1 (imageFamily e B))
    (fun v => vertexColor1_image e B v) (fun a => edgeColor1_image e B a) v

theorem edgeColor2_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) (a : Finset (Fin 13)) :
    edgeColor2 (imageFamily e B) (Finset.map e.toEmbedding a) = edgeColor2 B a := by
  rw [edgeColor2, edgeColor2]
  exact edgeStep_image e B (vertexColor1 B) (vertexColor1 (imageFamily e B))
    (edgeColor1 B) (edgeColor1 (imageFamily e B))
    (fun v => vertexColor1_image e B v) (fun a => edgeColor1_image e B a) a

theorem supportCard_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) :
    supportCard (imageFamily e B) = supportCard B := by
  rw [supportCard, supportCard]
  have hunion : (imageFamily e B).biUnion id =
      (B.biUnion id).image fun v => e v := by
    calc (imageFamily e B).biUnion id
        = B.biUnion fun a => Finset.map e.toEmbedding a := by
            rw [imageFamily, Finset.image_biUnion]
            rfl
      _ = B.biUnion fun a => Finset.image (fun v => e v) a := by
            apply Finset.biUnion_congr rfl
            intro a _ha
            rw [Finset.map_eq_image]
            rfl
      _ = (B.biUnion id).image fun v => e v := by
            symm
            exact Finset.biUnion_image (s := B) (t := id) (f := fun v => e v)
  rw [hunion]
  exact Finset.card_image_of_injective _ e.injective

theorem imageFamily_card (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) :
    (imageFamily e B).card = B.card := by
  rw [imageFamily]
  exact Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)

theorem key64_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) :
    key64 (imageFamily e B) = key64 B := by
  have hvs :
      (Finset.univ.sum fun v => finalVertexPoly (vertexColor2 (imageFamily e B) v)) =
        Finset.univ.sum fun v => finalVertexPoly (vertexColor2 B v) := by
    symm
    refine Finset.sum_equiv e (s := Finset.univ) (t := Finset.univ)
      (f := fun v => finalVertexPoly (vertexColor2 B v))
      (g := fun v => finalVertexPoly (vertexColor2 (imageFamily e B) v)) ?_ ?_
    · intro v
      simp
    · intro v _hv
      exact (congrArg finalVertexPoly (vertexColor2_image e B v)).symm
  have hes :
      (imageFamily e B).sum (fun a => finalEdgePoly (edgeColor2 (imageFamily e B) a)) =
        B.sum fun a => finalEdgePoly (edgeColor2 B a) := by
    rw [imageFamily, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro a _ha
      exact congrArg finalEdgePoly (edgeColor2_image e B a)
    · intro a _ha b _hb hab
      exact (Finset.map_injective e.toEmbedding) hab
  rw [key64, key64, imageFamily_card, supportCard_image, hvs, hes]

theorem key_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) :
    key (imageFamily e B) = key B := by
  rw [key, key, supportCard_image, imageFamily_card, key64_image]

end ModPolyInvariantKey
#print axioms ModPolyInvariantKey.key_image
#print axioms ModPolyInvariantKey.key64_image
