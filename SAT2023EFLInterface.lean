import FiniteH4ExactLeafInterface

/-!
# SAT 2023 EFL interface for finite dense H4

This file separates the published computational theorem from the reduction logic.

Kirchweger–Peitl–Szeider, SAT 2023, Theorem 14, does **not** directly state the
ordinary EFL theorem for every linear space in the dense range.  It states the
`EFL'` theorem for `(n−1)`-reduced linear spaces.  Proposition 9 is the reduction
from an ordinary counterexample to a reduced counterexample with at least as many
hyperedges.  The interface below keeps those two inputs separate, so no reduction
step is hidden inside the computational theorem.

The elementary upper bound of `C(13,2)=78` edges is proved below as
`card_le_78_of_linearSpace13`, so it is not an external hypothesis.
-/

namespace SAT2023EFLInterface

open FiniteH4ExactLeafInterface

/-- Proper edge-coloring of a linear space on thirteen points with thirteen colors. -/
def EdgeColorable13 (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The paper's linear-space hypotheses, specialized to thirteen vertices. -/
def LinearSpace13 (L : Finset (Finset (Fin 13))) : Prop :=
  (∀ a ∈ L, 2 ≤ a.card) ∧
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) ∧
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)

/-- `(n−1)`-reduced at `n=13`: all large edges belong to a selected intersection
subgraph of minimum degree at least 12.  Pair edges may or may not be selected. -/
def IsReduced12 (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ S ⊆ L,
    S.Nonempty ∧
    (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    ∀ a ∈ S, 12 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card

/-- Proposition 9 of Kirchweger–Peitl–Szeider, specialized to `n=13`.
If an ordinary linear-space counterexample exists, reduction produces a reduced
linear-space counterexample with at least as many hyperedges. -/
def SAT2023Proposition9Reduction : Prop :=
  ∀ L : Finset (Finset (Fin 13)), LinearSpace13 L → ¬ EdgeColorable13 L →
    ∃ L' : Finset (Finset (Fin 13)),
      LinearSpace13 L' ∧ IsReduced12 L' ∧ L.card ≤ L'.card ∧ ¬ EdgeColorable13 L'

def vertexTransport (e : Fin 13 ≃ Fin 13) (L : Finset (Finset (Fin 13))) :
    Finset (Finset (Fin 13)) :=
  L.image fun a => a.map e.toEmbedding


theorem card_vertexTransport (e : Fin 13 ≃ Fin 13)
    (L : Finset (Finset (Fin 13))) :
    (vertexTransport e L).card = L.card := by
  classical
  rw [vertexTransport]
  exact Finset.card_image_of_injective L (Finset.map_injective e.toEmbedding)

theorem edgeColorable13_of_vertexTransport (e : Fin 13 ≃ Fin 13)
    (L : Finset (Finset (Fin 13)))
    (h : EdgeColorable13 (vertexTransport e L)) : EdgeColorable13 L := by
  classical
  obtain ⟨c', hc'⟩ := h
  refine ⟨fun A => c' ⟨A.val.map e.toEmbedding, by
    exact Finset.mem_image.mpr ⟨A.val, A.property, rfl⟩⟩, ?_⟩
  intro A B hne hxy
  let A' : vertexTransport e L := ⟨A.val.map e.toEmbedding, by
    exact Finset.mem_image.mpr ⟨A.val, A.property, rfl⟩⟩
  let B' : vertexTransport e L := ⟨B.val.map e.toEmbedding, by
    exact Finset.mem_image.mpr ⟨B.val, B.property, rfl⟩⟩
  have hneval : A.val.map e.toEmbedding ≠ B.val.map e.toEmbedding := by
    intro heq
    apply hne
    apply Subtype.ext
    exact Finset.map_injective e.toEmbedding heq
  have hnesub : A' ≠ B' := by
    intro heq
    apply hneval
    exact congrArg Subtype.val heq
  have hxyimg : (A'.val ∩ B'.val).Nonempty := by
    obtain ⟨x, hx⟩ := hxy
    rw [Finset.mem_inter] at hx
    refine ⟨e x, ?_⟩
    rw [Finset.mem_inter]
    constructor
    · rw [Finset.mem_map]
      exact ⟨x, hx.1, rfl⟩
    · rw [Finset.mem_map]
      exact ⟨x, hx.2, rfl⟩
  have hres := hc' A' B' hnesub hxyimg
  exact hres

theorem linearSpace13_vertexTransport (e : Fin 13 ≃ Fin 13)
    {L : Finset (Finset (Fin 13))} (hL : LinearSpace13 L) :
    LinearSpace13 (vertexTransport e L) := by
  classical
  obtain ⟨hsize, hlin, hcov⟩ := hL
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [vertexTransport, Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [Finset.card_map]
    exact hsize a ha
  · intro x hx y hy hne
    rw [vertexTransport, Finset.mem_image] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := by
      intro heq
      apply hne
      rw [heq]
    calc
      (a.map e.toEmbedding ∩ b.map e.toEmbedding).card
          = ((a ∩ b).map e.toEmbedding).card := by rw [Finset.map_inter]
      _ = (a ∩ b).card := Finset.card_map _
      _ ≤ 1 := hlin a ha b hb hab
  · intro i j hij
    have hijpre : e.symm i ≠ e.symm j := by
      intro heq
      apply hij
      exact e.symm.injective heq
    obtain ⟨a, ha, hi, hj⟩ := hcov (e.symm i) (e.symm j) hijpre
    refine ⟨a.map e.toEmbedding, ?_, ?_, ?_⟩
    · rw [vertexTransport, Finset.mem_image]
      exact ⟨a, ha, rfl⟩
    · rw [Finset.mem_map]
      exact ⟨e.symm i, hi, by simp⟩
    · rw [Finset.mem_map]
      exact ⟨e.symm j, hj, by simp⟩


theorem nonempty_inter_map_iff (e : Fin 13 ≃ Fin 13) (a b : Finset (Fin 13)) :
    (a.map e.toEmbedding ∩ b.map e.toEmbedding).Nonempty ↔ (a ∩ b).Nonempty := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_map] at hx
    obtain ⟨xa, hxa, rfl⟩ := hx.1
    rw [Finset.mem_map] at hx
    obtain ⟨xb, hxb, hb⟩ := hx.2
    have hxx : xb = xa := e.injective hb
    subst xb
    exact ⟨xa, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩
  · intro h
    obtain ⟨x, hx⟩ := h
    rw [Finset.mem_inter] at hx
    refine ⟨e x, ?_⟩
    rw [Finset.mem_inter]
    constructor
    · rw [Finset.mem_map]
      exact ⟨x, hx.1, rfl⟩
    · rw [Finset.mem_map]
      exact ⟨x, hx.2, rfl⟩

/-- The stronger reducedness notion directly matching the intended SMS search for a
chromatic-index lower bound of 14 on 13 vertices. -/
def IsReduced13 (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ S ⊆ L,
    S.Nonempty ∧
    (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card

/-- Strong dense-range computational theorem: every degree-13-reduced linear space with
13 vertices and 55–78 hyperedges is 13-edge-colorable.  This is the version closest to the
`--selectCriticalSubgraph 14` SMS encoding. -/
def SAT2023Theorem14N13DenseStrong : Prop :=
  ∀ L : Finset (Finset (Fin 13)), LinearSpace13 L → IsReduced13 L →
    55 ≤ L.card → L.card ≤ 78 → EdgeColorable13 L


theorem vertex_degree_atleast_two_of_linearSpace13_of_two_edges
    (L : Finset (Finset (Fin 13))) (hL : LinearSpace13 L)
    (hcardL : 2 ≤ L.card) (v : Fin 13) :
    2 ≤ (L.filter fun a => v ∈ a).card := by
  classical
  obtain ⟨hsize, hlin, hcov⟩ := hL
  by_contra hnot
  have hlt : (L.filter fun a => v ∈ a).card < 2 := by omega
  let w : Fin 13 := if v = 0 then 1 else 0
  have hwv : w ≠ v := by
    unfold w
    split
    · rename_i hv
      subst v
      norm_num
    · rename_i hv
      exact fun h => hv h.symm
  obtain ⟨e0, he0L, hv0, hw0⟩ := hcov v w (fun h => hwv h.symm)
  have he0mem : e0 ∈ L.filter fun a => v ∈ a := by
    rw [Finset.mem_filter]
    exact ⟨he0L, hv0⟩
  have hpos : 0 < (L.filter fun a => v ∈ a).card := by
    rw [Finset.card_pos]
    exact ⟨e0, he0mem⟩
  have hone : (L.filter fun a => v ∈ a).card = 1 := by omega
  rw [Finset.card_eq_one] at hone
  obtain ⟨e, hfilt⟩ := hone
  have hemem : e ∈ L.filter fun a => v ∈ a := by
    rw [hfilt]
    simp
  rw [Finset.mem_filter] at hemem
  obtain ⟨heL, hve⟩ := hemem
  have hall : ∀ x : Fin 13, x ∈ e := by
    intro x
    by_cases hxv : x = v
    · subst x
      exact hve
    · obtain ⟨f, hfL, hvf, hxf⟩ := hcov v x (fun h => hxv h.symm)
      have hfmem : f ∈ L.filter fun a => v ∈ a := by
        rw [Finset.mem_filter]
        exact ⟨hfL, hvf⟩
      have hfe : f = e := by
        have : f ∈ ({e} : Finset (Finset (Fin 13))) := by
          rw [← hfilt]
          exact hfmem
        simpa using this
      subst f
      exact hxf
  have heuniv : e = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    exact hall
  have hLlt : 1 < L.card := by omega
  rw [Finset.one_lt_card] at hLlt
  obtain ⟨a, haL, b, hbL, hab⟩ := hLlt
  have hneither : ∃ f ∈ L, f ≠ e := by
    by_cases hae : a = e
    · refine ⟨b, hbL, ?_⟩
      intro hbe
      apply hab
      rw [hae, hbe]
    · exact ⟨a, haL, hae⟩
  obtain ⟨f, hfL, hfe⟩ := hneither
  have hfsize := hsize f hfL
  have hflarge : 1 < f.card := by omega
  rw [Finset.one_lt_card] at hflarge
  obtain ⟨x, hxf, y, hyf, hxy⟩ := hflarge
  have hsub : ({x, y} : Finset (Fin 13)) ⊆ e ∩ f := by
    intro z hz
    have hzmem : z = x ∨ z = y := by simpa using hz
    rw [Finset.mem_inter]
    rcases hzmem with hzx | hzy
    · subst z
      exact ⟨hall x, hxf⟩
    · subst z
      exact ⟨hall y, hyf⟩
  have hpaircard : ({x, y} : Finset (Fin 13)).card = 2 := by simp [hxy]
  have hle2 : 2 ≤ (e ∩ f).card := by
    rw [← hpaircard]
    exact Finset.card_le_card hsub
  have hlin12 := hlin e heL f hfL hfe.symm
  omega

def ProperIndexedColoring {m : ℕ} (inter : Fin m → Fin m → Prop)
    (c : Fin m → Fin 13) : Prop :=
  ∀ i j, i ≠ j → inter i j → c i ≠ c j

def IndexedEdgeColorable {m : ℕ} (inter : Fin m → Fin m → Prop) : Prop :=
  ∃ c : Fin m → Fin 13, ProperIndexedColoring inter c

def ColoringClauseSatisfied {m : ℕ} (inter : Fin m → Fin m → Prop)
    (c : Fin m → Fin 13) : Prop :=
  ∃ i j, i ≠ j ∧ c i = c j ∧ inter i j

theorem coloringClauseSatisfied_of_not_indexedEdgeColorable
    {m : ℕ} {inter : Fin m → Fin m → Prop}
    (hnot : ¬ IndexedEdgeColorable inter) (c : Fin m → Fin 13) :
    ColoringClauseSatisfied inter c := by
  by_contra hno
  apply hnot
  refine ⟨c, ?_⟩
  intro i j hij hint hceq
  exact hno ⟨i, j, hij, hceq, hint⟩

def SAT2023StrongBucket (m : ℕ) : Prop :=
  ∀ L : Finset (Finset (Fin 13)), LinearSpace13 L → IsReduced13 L →
    L.card = m → EdgeColorable13 L

/-- Strong dense-range computational theorem restricted to the twelve buckets that can
actually occur in finite dense H4: `55≤m≤66`. -/
def SAT2023Theorem14N13DenseStrong66 : Prop :=
  ∀ L : Finset (Finset (Fin 13)), LinearSpace13 L → IsReduced13 L →
    55 ≤ L.card → L.card ≤ 66 → EdgeColorable13 L

/-- The `n=13`, `55≤m≤78` part of Theorem 14 of Kirchweger–Peitl–Szeider.
This is deliberately the reduced `EFL'` statement, not the ordinary EFL statement. -/
def SAT2023Theorem14N13Dense : Prop :=
  ∀ L : Finset (Finset (Fin 13)), LinearSpace13 L → IsReduced12 L →
    55 ≤ L.card → L.card ≤ 78 → EdgeColorable13 L

theorem isReduced13_vertexTransport (e : Fin 13 ≃ Fin 13)
    {L : Finset (Finset (Fin 13))} (h : IsReduced13 L) :
    IsReduced13 (vertexTransport e L) := by
  classical
  obtain ⟨S, hsub, hne, hlarge, hdeg⟩ := h
  let emb : Fin 13 ↪ Fin 13 := e.toEmbedding
  let f : Finset (Fin 13) → Finset (Fin 13) := fun a => a.map emb
  have hf : Function.Injective f := Finset.map_injective emb
  refine ⟨S.image f, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨a, haS, rfl⟩ := hx
    rw [vertexTransport, Finset.mem_image]
    exact ⟨a, hsub haS, rfl⟩
  · exact hne.image f
  · intro x hxL hxsize
    rw [vertexTransport, Finset.mem_image] at hxL
    obtain ⟨a, haL, rfl⟩ := hxL
    rw [Finset.card_map] at hxsize
    exact Finset.mem_image.mpr ⟨a, hlarge a haL hxsize, rfl⟩
  · intro x hxS
    rw [Finset.mem_image] at hxS
    obtain ⟨a, haS, rfl⟩ := hxS
    let T := (S.erase a).filter fun b => (a ∩ b).Nonempty
    let p : Finset (Fin 13) → Prop := fun y => ((f a) ∩ y).Nonempty
    have herase : (S.erase a).image f = (S.image f).erase (f a) :=
      Finset.image_erase hf S a
    have hpred :
        ((S.erase a).filter fun b => p (f b)) =
          ((S.erase a).filter fun b => (a ∩ b).Nonempty) := by
      apply Finset.filter_congr
      intro b hb
      exact nonempty_inter_map_iff e a b
    have hfilter :
        (((S.image f).erase (f a)).filter p) = T.image f := by
      rw [← herase]
      rw [Finset.filter_image]
      rw [hpred]
    have hcard :
        ((((S.image f).erase (f a)).filter p).card) = T.card := by
      rw [hfilter]
      exact Finset.card_image_of_injective T hf
    rw [hcard]
    exact hdeg a haS

theorem sum_edge_choose_two_eq_78_of_linearSpace13
    (L : Finset (Finset (Fin 13))) (hL : LinearSpace13 L) :
    ∑ a ∈ L, a.card.choose 2 = 78 := by
  classical
  obtain ⟨hsize, hlin, hcov⟩ := hL
  have hdisj : (↑L : Set (Finset (Fin 13))).PairwiseDisjoint
      (fun a => a.powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint (a.powersetCard 2) (b.powersetCard 2)
    rw [Finset.disjoint_left]
    intro p hpa hpb
    rw [Finset.mem_powersetCard] at hpa hpb
    have hsub : p ⊆ a ∩ b := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨hpa.1 hx, hpb.1 hx⟩
    have hcard : 2 ≤ (a ∩ b).card := by
      rw [← hpa.2]
      exact Finset.card_le_card hsub
    have hle := hlin a ha b hb hab
    omega
  have hcardT : (L.biUnion fun a => a.powersetCard 2).card =
      ∑ a ∈ L, (a.powersetCard 2).card := Finset.card_biUnion hdisj
  have hTsub : (L.biUnion fun a => a.powersetCard 2) ⊆ Finset.univ.powersetCard 2 := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨a, -, hpa⟩ := hp
    rw [Finset.mem_powersetCard] at hpa ⊢
    exact ⟨Finset.subset_univ _, hpa.2⟩
  have hUT : (Finset.univ.powersetCard 2 : Finset (Finset (Fin 13))) ⊆
      L.biUnion fun a => a.powersetCard 2 := by
    intro p hp
    rw [Finset.mem_powersetCard] at hp
    rw [Finset.card_eq_two] at hp
    obtain ⟨i, j, hij, rfl⟩ := hp.2
    obtain ⟨e, he, hi, hj⟩ := hcov i j hij
    rw [Finset.mem_biUnion]
    refine ⟨e, he, ?_⟩
    rw [Finset.mem_powersetCard]
    constructor
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact hi
      · exact hj
    · rw [Finset.card_eq_two]
      exact ⟨i, j, hij, rfl⟩
  have hUcard : (Finset.univ.powersetCard 2 : Finset (Finset (Fin 13))).card = 78 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  have hTU : (L.biUnion fun a => a.powersetCard 2) = Finset.univ.powersetCard 2 :=
    Finset.Subset.antisymm hTsub hUT
  rw [← hUcard, ← hTU, hcardT]
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [Finset.card_powersetCard]

theorem card_le_66_of_linearSpace13_of_six_large
    (L : Finset (Finset (Fin 13))) (hL : LinearSpace13 L)
    (hlarge6 : 6 ≤ (L.filter fun b => 3 ≤ b.card).card) :
    L.card ≤ 66 := by
  classical
  have hsum78 := sum_edge_choose_two_eq_78_of_linearSpace13 L hL
  obtain ⟨hsize, -, -⟩ := hL
  let score : Finset (Fin 13) → ℕ := fun a => 1 + if 3 ≤ a.card then 2 else 0
  have hle : (∑ a ∈ L, score a) ≤ 78 := by
    rw [← hsum78]
    refine Finset.sum_le_sum ?_
    intro a ha
    by_cases hl : 3 ≤ a.card
    · have hc3 : 3 ≤ a.card.choose 2 := by
        have hmono := Nat.choose_le_choose 2 hl
        norm_num at hmono
        exact hmono
      simp [score, hl]
      omega
    · have hc1 : 1 ≤ a.card.choose 2 := by
        have hpos := Nat.choose_pos (hsize a ha)
        omega
      simp [score, hl]
      exact hc1
  have hleft : (∑ a ∈ L, score a) =
      L.card + 2 * (L.filter fun b => 3 ≤ b.card).card := by
    rw [Finset.sum_add_distrib]
    have hone : (∑ a ∈ L, (1 : ℕ)) = L.card := by
      rw [Finset.sum_const]
      simp
    have htwo : (∑ a ∈ L, if 3 ≤ a.card then (2 : ℕ) else 0) =
        2 * (L.filter fun b => 3 ≤ b.card).card := by
      rw [Finset.card_filter]
      symm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro a ha
      by_cases hl : 3 ≤ a.card <;> simp [hl]
    rw [hone, htwo]
  rw [hleft] at hle
  omega

theorem card_le_78_of_linearSpace13 (L : Finset (Finset (Fin 13)))
    (hL : LinearSpace13 L) : L.card ≤ 78 := by
  classical
  obtain ⟨hsize, hlin, -⟩ := hL
  have hdisj : (↑L : Set (Finset (Fin 13))).PairwiseDisjoint
      (fun a => a.powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint (a.powersetCard 2) (b.powersetCard 2)
    rw [Finset.disjoint_left]
    intro p hpa hpb
    rw [Finset.mem_powersetCard] at hpa hpb
    have hsub : p ⊆ a ∩ b := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨hpa.1 hx, hpb.1 hx⟩
    have hcard : 2 ≤ (a ∩ b).card := by
      rw [← hpa.2]
      exact Finset.card_le_card hsub
    have hle := hlin a ha b hb hab
    omega
  have hcardT : (L.biUnion fun a => a.powersetCard 2).card = ∑ a ∈ L, (a.powersetCard 2).card := by
    exact Finset.card_biUnion hdisj
  have hleT : L.card ≤ (L.biUnion fun a => a.powersetCard 2).card := by
    rw [hcardT, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum ?_
    intro a ha
    rw [Finset.card_powersetCard]
    have hpos := Nat.choose_pos (hsize a ha)
    omega
  have hTsub : (L.biUnion fun a => a.powersetCard 2) ⊆ Finset.univ.powersetCard 2 := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨a, -, hpa⟩ := hp
    rw [Finset.mem_powersetCard] at hpa ⊢
    exact ⟨Finset.subset_univ _, hpa.2⟩
  have hUcard : (Finset.univ.powersetCard 2 : Finset (Finset (Fin 13))).card = 78 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  have hTle : (L.biUnion fun a => a.powersetCard 2).card ≤ 78 := by
    rw [← hUcard]
    exact Finset.card_le_card hTsub
  exact le_trans hleT hTle

/-- Combine Theorem 14 with the Proposition 9 reduction.  The dense-range ordinary
EFL conclusion follows by contradiction: any counterexample would reduce to a
reduced counterexample whose edge count still lies in `[55,78]`. -/
theorem efl13_dense_of_sat2023
    (hprop9 : SAT2023Proposition9Reduction)
    (hthm14 : SAT2023Theorem14N13Dense)
    (L : Finset (Finset (Fin 13))) (hL : LinearSpace13 L) (hm : 55 ≤ L.card) :
    EdgeColorable13 L := by
  classical
  by_contra hno
  obtain ⟨L', hL', hred, hge, hno'⟩ := hprop9 L hL hno
  have hm' : 55 ≤ L'.card := le_trans hm hge
  have hle' : L'.card ≤ 78 := card_le_78_of_linearSpace13 L' hL'
  exact hno' (hthm14 L' hL' hred hm' hle')




theorem strong66_of_buckets
    (h55 : SAT2023StrongBucket 55) (h56 : SAT2023StrongBucket 56)
    (h57 : SAT2023StrongBucket 57) (h58 : SAT2023StrongBucket 58)
    (h59 : SAT2023StrongBucket 59) (h60 : SAT2023StrongBucket 60)
    (h61 : SAT2023StrongBucket 61) (h62 : SAT2023StrongBucket 62)
    (h63 : SAT2023StrongBucket 63) (h64 : SAT2023StrongBucket 64)
    (h65 : SAT2023StrongBucket 65) (h66 : SAT2023StrongBucket 66) :
    SAT2023Theorem14N13DenseStrong66 := by
  intro L hlin hred hlo hhi
  let m := L.card
  have hm : m = L.card := rfl
  have hlo' : 55 ≤ m := hlo
  have hhi' : m ≤ 66 := hhi
  interval_cases m
  · exact h55 L hlin hred hm.symm
  · exact h56 L hlin hred hm.symm
  · exact h57 L hlin hred hm.symm
  · exact h58 L hlin hred hm.symm
  · exact h59 L hlin hred hm.symm
  · exact h60 L hlin hred hm.symm
  · exact h61 L hlin hred hm.symm
  · exact h62 L hlin hred hm.symm
  · exact h63 L hlin hred hm.symm
  · exact h64 L hlin hred hm.symm
  · exact h65 L hlin hred hm.symm
  · exact h66 L hlin hred hm.symm

/-- Direct reduction for finite dense H4 using only the twelve buckets `m=55…66`.
The upper bound is not an extra hypothesis: at least six large lines force cost at least 12,
hence `m≤66`. -/
theorem finiteDenseH4_of_sat2023_strong66
    (hstrong : SAT2023Theorem14N13DenseStrong66) :
    FiniteDenseH4 := by
  intro L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  obtain ⟨S, hsub, hlarge, hdeg, hcardS, -, -⟩ := hcore
  have hne : S.Nonempty := by
    rw [← Finset.card_pos]
    omega
  have hred : IsReduced13 L := ⟨S, hsub, hne, hlarge, hdeg⟩
  have hle66 : L.card ≤ 66 :=
    card_le_66_of_linearSpace13_of_six_large L ⟨hsize, hlin, hcov⟩ hm6
  exact hstrong L ⟨hsize, hlin, hcov⟩ hred hcard55 hle66

/-- Direct reduction for the exact finite dense H4 leaf using the stronger SMS-encoding
form of the computation.  This needs no reduction theorem at all: the critical-core degree
in finite dense H4 is exactly 13. -/
theorem finiteDenseH4_of_sat2023_strong
    (hstrong : SAT2023Theorem14N13DenseStrong) :
    FiniteDenseH4 := by
  intro L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  obtain ⟨S, hsub, hlarge, hdeg, hcardS, -, -⟩ := hcore
  have hne : S.Nonempty := by
    rw [← Finset.card_pos]
    omega
  have hred : IsReduced13 L := ⟨S, hsub, hne, hlarge, hdeg⟩
  exact hstrong L ⟨hsize, hlin, hcov⟩ hred hcard55
    (card_le_78_of_linearSpace13 L ⟨hsize, hlin, hcov⟩)

/-- Direct reduction for the exact finite dense H4 leaf.  Its critical-core hypothesis
already supplies a selected family containing all large lines with intersection degree at
least 13, hence in particular at least 12.  Thus the input is already `(13−1)`-reduced and
Theorem 14 applies directly; Proposition 9 and the `m′≥m` reduction are unnecessary here. -/
theorem finiteDenseH4_of_sat2023_direct
    (hthm14 : SAT2023Theorem14N13Dense) :
    FiniteDenseH4 := by
  intro L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  obtain ⟨S, hsub, hlarge, hdeg, hcardS, -, -⟩ := hcore
  have hne : S.Nonempty := by
    rw [← Finset.card_pos]
    omega
  have hred : IsReduced12 L := by
    refine ⟨S, hsub, hne, hlarge, ?_⟩
    intro a ha
    have hd := hdeg a ha
    omega
  exact hthm14 L ⟨hsize, hlin, hcov⟩ hred hcard55
    (card_le_78_of_linearSpace13 L ⟨hsize, hlin, hcov⟩)

/-- If the SAT 2023 dense-range theorem and its reduction are available, the exact
finite dense H4 leaf follows immediately.  All additional dense-H4 hypotheses are
irrelevant once the input is already a complete linear space with at least 55 lines. -/
theorem finiteDenseH4_of_sat2023
    (hprop9 : SAT2023Proposition9Reduction)
    (hthm14 : SAT2023Theorem14N13Dense) :
    FiniteDenseH4 := by
  intro L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  exact efl13_dense_of_sat2023 hprop9 hthm14 L ⟨hsize, hlin, hcov⟩ hcard55

#print axioms card_vertexTransport
#print axioms edgeColorable13_of_vertexTransport
#print axioms linearSpace13_vertexTransport
#print axioms isReduced13_vertexTransport
#print axioms vertex_degree_atleast_two_of_linearSpace13_of_two_edges
#print axioms coloringClauseSatisfied_of_not_indexedEdgeColorable
#print axioms strong66_of_buckets
#print axioms finiteDenseH4_of_sat2023_strong66
#print axioms efl13_dense_of_sat2023
#print axioms finiteDenseH4_of_sat2023_strong
#print axioms finiteDenseH4_of_sat2023_direct
#print axioms finiteDenseH4_of_sat2023

end SAT2023EFLInterface
