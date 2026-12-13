import Mathlib

/-!
Small exact modular symmetric-polynomial invariant key prototype.

All arithmetic color updates are truncated modulo `2^64`.  The key is not intended to be injective;
it is a deterministic permutation-invariant routing invariant whose measured round-2 buckets are small.
-/

namespace Xorshift16InvariantKey

def modulus : Nat := 2^16
def wrap64 (x : Nat) : Nat := x % modulus

def mx (x c : Nat) : Nat :=
  let y := (x + c) % modulus
  let z := y ^^^ (y >>> 7)
  let w := (z + (z <<< 3) + 31159) % modulus
  w ^^^ (w >>> 5)

def vertexPoly (x : Nat) : Nat := mx x 54929
def edgePoly (x : Nat) : Nat := mx x 52015
def finalVertexPoly (x : Nat) : Nat := mx x 30731
def finalEdgePoly (x : Nat) : Nat := mx x 39043 + 3 * x

def incident (B : Finset (Finset (Fin 13))) (v : Fin 13) : Finset (Finset (Fin 13)) :=
  B.filter fun a => v ∈ a

def countIncidentCard (B : Finset (Finset (Fin 13))) (v : Fin 13) (n : Nat) : Nat :=
  ((incident B v).filter fun a => a.card = n).card

/-- Exact small initial vertex color: degree plus counts of incident lines of sizes 3/4/5. -/
def vertexColor0 (B : Finset (Finset (Fin 13))) (v : Fin 13) : Nat :=
  (incident B v).card +
    12 * countIncidentCard B v 3 +
    144 * countIncidentCard B v 4 +
    1728 * countIncidentCard B v 5

def edgeColor0 (_B : Finset (Finset (Fin 13))) (a : Finset (Fin 13)) : Nat := a.card

def vertexStep
    (vc : Fin 13 → Nat) (ec : Finset (Fin 13) → Nat)
    (B : Finset (Finset (Fin 13))) (v : Fin 13) : Nat :=
  wrap64 (vc v + (incident B v).sum fun a => vertexPoly (ec a))

def edgeStep
    (vc : Fin 13 → Nat) (ec : Finset (Fin 13) → Nat)
    (_B : Finset (Finset (Fin 13))) (a : Finset (Fin 13)) : Nat :=
  wrap64 (ec a + a.sum fun v => edgePoly (vc v))

def vertexColor1 (B : Finset (Finset (Fin 13))) (v : Fin 13) : Nat :=
  vertexStep (vertexColor0 B) (edgeColor0 B) B v

def edgeColor1 (B : Finset (Finset (Fin 13))) (a : Finset (Fin 13)) : Nat :=
  edgeStep (vertexColor0 B) (edgeColor0 B) B a

def vertexColor2 (B : Finset (Finset (Fin 13))) (v : Fin 13) : Nat :=
  vertexStep (vertexColor1 B) (edgeColor1 B) B v

def edgeColor2 (B : Finset (Finset (Fin 13))) (a : Finset (Fin 13)) : Nat :=
  edgeStep (vertexColor1 B) (edgeColor1 B) B a

def vertexColor3 (B : Finset (Finset (Fin 13))) (v : Fin 13) : Nat :=
  vertexStep (vertexColor2 B) (edgeColor2 B) B v

def edgeColor3 (B : Finset (Finset (Fin 13))) (a : Finset (Fin 13)) : Nat :=
  edgeStep (vertexColor2 B) (edgeColor2 B) B a

def vertexColor4 (B : Finset (Finset (Fin 13))) (v : Fin 13) : Nat :=
  vertexStep (vertexColor3 B) (edgeColor3 B) B v

def edgeColor4 (B : Finset (Finset (Fin 13))) (a : Finset (Fin 13)) : Nat :=
  edgeStep (vertexColor3 B) (edgeColor3 B) B a


def supportCard (B : Finset (Finset (Fin 13))) : Nat := (B.biUnion id).card

/-- Low 16 bits after a fourth simultaneous refinement round. -/
def key64r4 (B : Finset (Finset (Fin 13))) : Nat :=
  wrap64 (B.card + 13 * supportCard B +
    (Finset.univ.sum fun v => finalVertexPoly (vertexColor4 B v)) +
    B.sum fun a => finalEdgePoly (edgeColor4 B a))

/-- Round-4 routing key, with the same support/card packing as `key`. -/
def key4 (B : Finset (Finset (Fin 13))) : Nat :=
  (supportCard B * 16 + B.card) * modulus + key64r4 B

/-- Low 64 bits of the round-2 invariant. -/
def key64 (B : Finset (Finset (Fin 13))) : Nat :=
  wrap64 (B.card + 13 * supportCard B +
    (Finset.univ.sum fun v => finalVertexPoly (vertexColor2 B v)) +
    B.sum fun a => finalEdgePoly (edgeColor2 B a))

/-- Full routing key, lexicographically packing support, line count, and the round-2 invariant bits. -/
def key (B : Finset (Finset (Fin 13))) : Nat :=
  (supportCard B * 16 + B.card) * modulus + key64 B

/-- Low 64 bits after a third simultaneous refinement round. -/
def key64r3 (B : Finset (Finset (Fin 13))) : Nat :=
  wrap64 (B.card + 13 * supportCard B +
    (Finset.univ.sum fun v => finalVertexPoly (vertexColor3 B v)) +
    B.sum fun a => finalEdgePoly (edgeColor3 B a))

/-- Round-3 routing key, with the same support/card packing as `key`. -/
def key3 (B : Finset (Finset (Fin 13))) : Nat :=
  (supportCard B * 16 + B.card) * modulus + key64r3 B

end Xorshift16InvariantKey

namespace Xorshift16InvariantKey

def imageFamily (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  B.image (Finset.map e.toEmbedding)

theorem mem_imageFamily {e : Fin 13 ≃ Fin 13} {B : Finset (Finset (Fin 13))} {a : Finset (Fin 13)} :
    a ∈ imageFamily e B ↔ ∃ b ∈ B, Finset.map e.toEmbedding b = a := by
  simp [imageFamily]

theorem vertex_mem_map_iff (e : Fin 13 ≃ Fin 13) (a : Finset (Fin 13)) (v : Fin 13) :
    e v ∈ Finset.map e.toEmbedding a ↔ v ∈ a := by
  simp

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

theorem vertexColor3_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) (v : Fin 13) :
    vertexColor3 (imageFamily e B) (e v) = vertexColor3 B v := by
  rw [vertexColor3, vertexColor3]
  exact vertexStep_image e B (vertexColor2 B) (vertexColor2 (imageFamily e B))
    (edgeColor2 B) (edgeColor2 (imageFamily e B))
    (fun v => vertexColor2_image e B v) (fun a => edgeColor2_image e B a) v

theorem edgeColor3_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) (a : Finset (Fin 13)) :
    edgeColor3 (imageFamily e B) (Finset.map e.toEmbedding a) = edgeColor3 B a := by
  rw [edgeColor3, edgeColor3]
  exact edgeStep_image e B (vertexColor2 B) (vertexColor2 (imageFamily e B))
    (edgeColor2 B) (edgeColor2 (imageFamily e B))
    (fun v => vertexColor2_image e B v) (fun a => edgeColor2_image e B a) a

theorem vertexColor4_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) (v : Fin 13) :
    vertexColor4 (imageFamily e B) (e v) = vertexColor4 B v := by
  rw [vertexColor4, vertexColor4]
  exact vertexStep_image e B (vertexColor3 B) (vertexColor3 (imageFamily e B))
    (edgeColor3 B) (edgeColor3 (imageFamily e B))
    (fun v => vertexColor3_image e B v) (fun a => edgeColor3_image e B a) v

theorem edgeColor4_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) (a : Finset (Fin 13)) :
    edgeColor4 (imageFamily e B) (Finset.map e.toEmbedding a) = edgeColor4 B a := by
  rw [edgeColor4, edgeColor4]
  exact edgeStep_image e B (vertexColor3 B) (vertexColor3 (imageFamily e B))
    (edgeColor3 B) (edgeColor3 (imageFamily e B))
    (fun v => vertexColor3_image e B v) (fun a => edgeColor3_image e B a) a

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

theorem supportCard_le_13 (B : Finset (Finset (Fin 13))) :
    supportCard B ≤ 13 := by
  rw [supportCard]
  have hsub : B.biUnion id ⊆ Finset.univ := by
    intro v _hv
    exact Finset.mem_univ v
  simpa using Finset.card_le_card hsub

theorem key64r3_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) :
    key64r3 (imageFamily e B) = key64r3 B := by
  have hvs :
      (Finset.univ.sum fun v => finalVertexPoly (vertexColor3 (imageFamily e B) v)) =
        Finset.univ.sum fun v => finalVertexPoly (vertexColor3 B v) := by
    symm
    refine Finset.sum_equiv e (s := Finset.univ) (t := Finset.univ)
      (f := fun v => finalVertexPoly (vertexColor3 B v))
      (g := fun v => finalVertexPoly (vertexColor3 (imageFamily e B) v)) ?_ ?_
    · intro v
      simp
    · intro v _hv
      exact (congrArg finalVertexPoly (vertexColor3_image e B v)).symm
  have hes :
      (imageFamily e B).sum (fun a => finalEdgePoly (edgeColor3 (imageFamily e B) a)) =
        B.sum fun a => finalEdgePoly (edgeColor3 B a) := by
    rw [imageFamily, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro a _ha
      exact congrArg finalEdgePoly (edgeColor3_image e B a)
    · intro a _ha b _hb hab
      exact (Finset.map_injective e.toEmbedding) hab
  rw [key64r3, key64r3, imageFamily_card, supportCard_image, hvs, hes]

theorem key3_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) :
    key3 (imageFamily e B) = key3 B := by
  rw [key3, key3, supportCard_image, imageFamily_card, key64r3_image]

theorem key64r4_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) :
    key64r4 (imageFamily e B) = key64r4 B := by
  have hvs :
      (Finset.univ.sum fun v => finalVertexPoly (vertexColor4 (imageFamily e B) v)) =
        Finset.univ.sum fun v => finalVertexPoly (vertexColor4 B v) := by
    symm
    refine Finset.sum_equiv e (s := Finset.univ) (t := Finset.univ)
      (f := fun v => finalVertexPoly (vertexColor4 B v))
      (g := fun v => finalVertexPoly (vertexColor4 (imageFamily e B) v)) ?_ ?_
    · intro v
      simp
    · intro v _hv
      exact (congrArg finalVertexPoly (vertexColor4_image e B v)).symm
  have hes :
      (imageFamily e B).sum (fun a => finalEdgePoly (edgeColor4 (imageFamily e B) a)) =
        B.sum fun a => finalEdgePoly (edgeColor4 B a) := by
    rw [imageFamily, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro a _ha
      exact congrArg finalEdgePoly (edgeColor4_image e B a)
    · intro a _ha b _hb hab
      exact (Finset.map_injective e.toEmbedding) hab
  rw [key64r4, key64r4, imageFamily_card, supportCard_image, hvs, hes]

theorem key4_image (e : Fin 13 ≃ Fin 13) (B : Finset (Finset (Fin 13))) :
    key4 (imageFamily e B) = key4 B := by
  rw [key4, key4, supportCard_image, imageFamily_card, key64r4_image]

theorem key64r4_lt_modulus (B : Finset (Finset (Fin 13))) :
    key64r4 B < modulus := by
  rw [key64r4, wrap64]
  exact Nat.mod_lt _ (by rw [modulus]; norm_num)

theorem key4_lt_rootBound_of_card_le (B : Finset (Finset (Fin 13))) (hcard : B.card ≤ 11) :
    key4 B < 220 * modulus := by
  rw [key4]
  have hs := supportCard_le_13 B
  have hk := key64r4_lt_modulus B
  have hhigh : supportCard B * 16 + B.card ≤ 219 := by omega
  have hmul : (supportCard B * 16 + B.card) * modulus ≤ 219 * modulus :=
    Nat.mul_le_mul_right modulus hhigh
  omega

#print axioms key4_image
#print axioms key4_lt_rootBound_of_card_le

theorem key64r3_lt_modulus (B : Finset (Finset (Fin 13))) :
    key64r3 B < modulus := by
  rw [key64r3, wrap64]
  exact Nat.mod_lt _ (by rw [modulus]; norm_num)

theorem key3_lt_rootBound_of_card_le (B : Finset (Finset (Fin 13))) (hcard : B.card ≤ 11) :
    key3 B < 220 * modulus := by
  rw [key3]
  have hs := supportCard_le_13 B
  have hk := key64r3_lt_modulus B
  have hhigh : supportCard B * 16 + B.card ≤ 219 := by omega
  have hmul : (supportCard B * 16 + B.card) * modulus ≤ 219 * modulus :=
    Nat.mul_le_mul_right modulus hhigh
  omega

theorem key64_lt_modulus (B : Finset (Finset (Fin 13))) :
    key64 B < modulus := by
  rw [key64, wrap64]
  exact Nat.mod_lt _ (by rw [modulus]; norm_num)

/-- Universal root interval for valid dense families: support is at most 13 and cardinality at most 11. -/
theorem key_lt_rootBound_of_card_le (B : Finset (Finset (Fin 13))) (hcard : B.card ≤ 11) :
    key B < 220 * modulus := by
  rw [key]
  have hs := supportCard_le_13 B
  have hk := key64_lt_modulus B
  have hhigh : supportCard B * 16 + B.card ≤ 219 := by omega
  have hmul : (supportCard B * 16 + B.card) * modulus ≤ 219 * modulus :=
    Nat.mul_le_mul_right modulus hhigh
  omega


def inlineKey (F : Finset (Finset (Fin 13))) : Nat :=
  let I := fun v => F.filter fun a => v ∈ a
  let cI := fun v n => ((I v).filter fun a => a.card = n).card
  let v0 := fun v => (I v).card + 12 * cI v 3 + 144 * cI v 4 + 1728 * cI v 5
  let e0 := fun a => a.card
  let mx := fun x c => let y := (x + c) % (2 ^ 16)
  let z := y ^^^ (y >>> 7)
  let w := (z + (z <<< 3) + 31159) % (2 ^ 16)
  w ^^^ (w >>> 5)
  let vs := fun vc ec v => (vc v + (I v).sum fun a => mx (ec a) 54929) % (2 ^ 16)
  let es := fun vc ec a => (ec a + a.sum fun v => mx (vc v) 52015) % (2 ^ 16)
  let v1 := fun v => vs v0 e0 v
  let e1 := fun a => es v0 e0 a
  let v2 := fun v => vs v1 e1 v
  let e2 := fun a => es v1 e1 a
  let v3 := fun v => vs v2 e2 v
  let e3 := fun a => es v2 e2 a
  let v4 := fun v => vs v3 e3 v
  let e4 := fun a => es v3 e3 a
  let fv := fun x => mx x 30731
  let fe := fun x => mx x 39043 + 3 * x
  let s := (F.biUnion id).card
  (s * 16 + F.card) * (2 ^ 16) +
  (F.card + 13 * s + (Finset.univ.sum fun v => fv (v4 v)) +
  F.sum fun a => fe (e4 a)) % (2 ^ 16)

theorem inlineKey_eq_key4 (F : Finset (Finset (Fin 13))) :
    inlineKey F = key4 F := by
  rfl

#print axioms inlineKey_eq_key4

end Xorshift16InvariantKey
