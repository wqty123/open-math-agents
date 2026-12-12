import ExactH4EnumerationInterface
import E19m.SplitCompute

/-!
# Exact reconstruction of an H4 line family from its large blocks

Every pair of vertices is covered by an H4 line.  If the pair is not covered by a large
line, the covering line is forced to be exactly that pair.  Hence the full line family is
the large-block family together with precisely the implicit pair lines used by the split
certificates.
-/

namespace ExactH4CompletionReconstruction

open Finset
open scoped Classical
open FiniteH4MasterIntegration
open Order8LowcliqueOMAAdapter
open E19Split
open E19Atomic E19AtomicMask

lemma decode_pairMask13 {i j : Fin 13} (hne : i ≠ j) :
    decode 13 (pairMask (i.val, j.val)) = {i, j} := by
  ext v
  rw [mem_insert, mem_singleton]
  simp only [decode, mem_filter, mem_univ, true_and]
  rw [pairMask]
  unfold bit
  rw [pairMask_bit]
  constructor
  · intro h
    rcases h with h | h <;> [left; right] <;> exact Fin.ext h
  · intro h
    rcases h with rfl | rfl
    · left; rfl
    · right; rfl



/-- Semantic uncovered pair-lines of a big-line family. -/
def uncoveredPairLines (B : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  ((Finset.univ : Finset (Fin 13)).powersetCard 2).filter fun e =>
    ∀ A ∈ B, ¬ e ⊆ A

theorem mem_pairIndicesX {n i j : Nat} :
    (i, j) ∈ pairIndicesX n ↔ i < n ∧ i < j ∧ j < n := by
  unfold pairIndicesX
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hb⟩
    rw [List.mem_range] at ha
    rw [List.mem_map] at hb
    rcases hb with ⟨b, hb, hab⟩
    rw [List.mem_range'] at hb
    rcases hb with ⟨t, ht, rfl⟩
    have hi : a = i := congrArg Prod.fst hab
    have hj : a + 1 + 1 * t = j := congrArg Prod.snd hab
    omega
  · rintro ⟨hin, hij, hjn⟩
    refine ⟨i, ?_, ?_⟩
    · rw [List.mem_range]; exact hin
    · rw [List.mem_map]
      refine ⟨j, ?_, rfl⟩
      rw [List.mem_range']
      refine ⟨j-i-1, ?_, ?_⟩
      · omega
      · omega

#print axioms mem_pairIndicesX


theorem mem_implicitPairBlocks_iff {n : Nat} {blocks : List Nat} {m : Nat} :
    m ∈ implicitPairBlocks n blocks ↔
      ∃ i j : Nat, i < n ∧ i < j ∧ j < n ∧
        m = pairMask (i, j) ∧ coverCount blocks m = 0 := by
  unfold implicitPairBlocks
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨i,j⟩, hij, hm⟩
    rw [mem_pairIndicesX] at hij
    by_cases hcov : coverCount blocks (pairMask (i,j)) = 0
    · simp [hcov] at hm
      exact ⟨i,j,hij.1,hij.2.1,hij.2.2,hm.symm,by simpa [hm] using hcov⟩
    · simp [hcov] at hm
  · rintro ⟨i,j,hin,hij,hjn,rfl,hcov⟩
    refine ⟨(i,j), ?_, ?_⟩
    · rw [mem_pairIndicesX]; exact ⟨hin,hij,hjn⟩
    · simp [hcov]

#print axioms mem_implicitPairBlocks_iff


theorem covers_encode_pairMask13 {A : Finset (Fin 13)} {i j : Fin 13} (_hne : i ≠ j) :
    covers (encode A) (pairMask (i.val, j.val)) = true ↔ i ∈ A ∧ j ∈ A := by
  unfold covers pairMask bit
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have hi := congrArg (fun x : Nat => x.testBit i.val) h
    have hj := congrArg (fun x : Nat => x.testBit j.val) h
    rw [Nat.testBit_and] at hi hj
    have hpi : (((1 <<< i.val) ||| (1 <<< j.val)).testBit i.val) = true := by
      rw [pairMask_bit]; exact Or.inl rfl
    have hpj : (((1 <<< i.val) ||| (1 <<< j.val)).testBit j.val) = true := by
      rw [pairMask_bit]; exact Or.inr rfl
    rw [hpi] at hi
    rw [hpj] at hj
    simp at hi hj
    exact ⟨(testBit_encode A i).mp hi, (testBit_encode A j).mp hj⟩
  · intro h
    apply Nat.eq_of_testBit_eq
    intro v
    rw [Nat.testBit_and]
    by_cases hv : (((1 <<< i.val) ||| (1 <<< j.val)).testBit v) = true
    · rw [pairMask_bit] at hv
      rcases hv with rfl | rfl
      · have hb : (encode A).testBit i.val = true := (testBit_encode A i).mpr h.1
        simp [hb]
      · have hb : (encode A).testBit j.val = true := (testBit_encode A j).mpr h.2
        simp [hb]
    · simp [hv]

#print axioms covers_encode_pairMask13


theorem coverCount_largeBlocks_eq_zero_iff
    (B : Finset (Finset (Fin 13))) {i j : Fin 13} (hne : i ≠ j) :
    coverCount (B.toList.map encode) (pairMask (i.val, j.val)) = 0 ↔
      ∀ A ∈ B, ¬ (i ∈ A ∧ j ∈ A) := by
  unfold coverCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h A hA hcov
    have hm : encode A ∈ B.toList.map encode := by
      rw [List.mem_map]
      exact ⟨A, Finset.mem_toList.mpr hA, rfl⟩
    have hcover : covers (encode A) (pairMask (i.val, j.val)) = true :=
      (covers_encode_pairMask13 hne).mpr hcov
    exact h (encode A) hm hcover
  · intro h m hm hcover
    rw [List.mem_map] at hm
    rcases hm with ⟨A, hA, rfl⟩
    have hcov := (covers_encode_pairMask13 hne).mp hcover
    exact h A (Finset.mem_toList.mp hA) hcov

#print axioms coverCount_largeBlocks_eq_zero_iff


/-- The exact geometric reconstruction: an H4 family consists of its large blocks plus
exactly the vertex pairs not already covered by those large blocks. -/
theorem exactH4_eq_largeBlocks_union_uncoveredPairLines
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L) :
    L = largeBlocks L ∪ uncoveredPairLines (largeBlocks L) := by
  classical
  ext e
  constructor
  · intro he
    rw [Finset.mem_union]
    by_cases hl : 3 ≤ e.card
    · left
      exact Finset.mem_filter.mpr ⟨he, hl⟩
    · right
      have hcard2 : e.card = 2 := by
        have h2 := h.hsize e he
        omega
      rw [uncoveredPairLines, Finset.mem_filter]
      constructor
      · simp [hcard2]
      · intro A hA hes
        have haL : A ∈ L := (Finset.mem_filter.mp hA).1
        have ha3 : 3 ≤ A.card := (Finset.mem_filter.mp hA).2
        have hne : e ≠ A := by
          intro heq
          rw [heq] at hcard2
          omega
        have hinter : e ∩ A = e := Finset.inter_eq_left.mpr hes
        have hle := h.hlin e he A haL hne
        rw [hinter, hcard2] at hle
        omega
  · intro he
    rw [Finset.mem_union] at he
    rcases he with hl | hp
    · exact (Finset.mem_filter.mp hl).1
    · rw [uncoveredPairLines, Finset.mem_filter] at hp
      have hp2raw : e ∈ (Finset.univ : Finset (Fin 13)).powersetCard 2 := hp.1
      have hcard2 : e.card = 2 := by
        have : e ⊆ (Finset.univ : Finset (Fin 13)) ∧ e.card = 2 := by
          simpa using hp2raw
        exact this.2
      obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hcard2
      obtain ⟨a, haL, hai, haj⟩ := h.hcov i j hij
      have hpairsub : {i,j} ⊆ a := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hai
        · exact haj
      by_cases hla : 3 ≤ a.card
      · have haLarge : a ∈ largeBlocks L := Finset.mem_filter.mpr ⟨haL, hla⟩
        exfalso
        exact hp.2 a haLarge hpairsub
      · have hcarda : a.card = 2 := by
          have h2 := h.hsize a haL
          omega
        have heq : {i,j} = a :=
          Finset.eq_of_subset_of_card_le hpairsub (by omega)
        rw [heq]
        exact haL

#print axioms exactH4_eq_largeBlocks_union_uncoveredPairLines


theorem image_decode_toFinset_append (l₁ l₂ : List Nat) :
    ((l₁ ++ l₂).toFinset.image (decode 13)) =
      l₁.toFinset.image (decode 13) ∪ l₂.toFinset.image (decode 13) := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨m, hm, rfl⟩
    have hm' : m ∈ l₁ ++ l₂ := by simpa using hm
    rw [List.mem_append] at hm'
    rw [Finset.mem_union]
    rcases hm' with hm1 | hm2
    · left; exact Finset.mem_image.mpr ⟨m, by simpa using hm1, rfl⟩
    · right; exact Finset.mem_image.mpr ⟨m, by simpa using hm2, rfl⟩
  · intro hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_image]
    rcases hx with hx | hx
    · rw [Finset.mem_image] at hx
      rcases hx with ⟨m, hm, rfl⟩
      exact ⟨m, by simpa using (List.mem_append_left l₂ (by simpa using hm)), rfl⟩
    · rw [Finset.mem_image] at hx
      rcases hx with ⟨m, hm, rfl⟩
      exact ⟨m, by simpa using (List.mem_append_right l₁ (by simpa using hm)), rfl⟩

theorem image_decode_largeMasks (B : Finset (Finset (Fin 13))) :
    ((B.toList.map encode).toFinset.image (decode 13)) = B := by
  ext x
  constructor
  · intro hx
    simp only [Finset.mem_image] at hx
    rcases hx with ⟨m, hm, hmx⟩
    have hm' : m ∈ B.toList.map encode := by simpa using hm
    rw [List.mem_map] at hm'
    rcases hm' with ⟨A, hA, rfl⟩
    rw [decode_encode] at hmx
    exact hmx ▸ Finset.mem_toList.mp hA
  · intro hx
    apply Finset.mem_image.mpr
    refine ⟨encode x, ?_, ?_⟩
    · simpa using (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩)
    · exact decode_encode x

#print axioms image_decode_toFinset_append
#print axioms image_decode_largeMasks


theorem pair_subset_iff {A : Finset (Fin 13)} {i j : Fin 13} :
    {i, j} ⊆ A ↔ i ∈ A ∧ j ∈ A := by
  constructor
  · intro h
    exact ⟨h (by simp), h (by simp)⟩
  · intro h x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h.1
    · exact h.2

#print axioms pair_subset_iff


/-- The computationally reconstructed implicit pair lines are exactly the semantic
uncovered pair-lines. -/
theorem image_decode_implicitPairBlocks_largeMasks (B : Finset (Finset (Fin 13))) :
    ((implicitPairBlocks 13 (B.toList.map encode)).toFinset.image (decode 13)) =
      uncoveredPairLines B := by
  classical
  ext x
  constructor
  · intro hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨m, hm, rfl⟩
    have hm' : m ∈ implicitPairBlocks 13 (B.toList.map encode) := by simpa using hm
    rw [mem_implicitPairBlocks_iff] at hm'
    rcases hm' with ⟨i,j,hin,hij,hjn,rfl,hcov0⟩
    let fi : Fin 13 := ⟨i,hin⟩
    let fj : Fin 13 := ⟨j,hjn⟩
    have hne : fi ≠ fj := by
      intro h
      have : i = j := congrArg Fin.val h
      omega
    have hnoA : ∀ A ∈ B, ¬ (fi ∈ A ∧ fj ∈ A) :=
      (coverCount_largeBlocks_eq_zero_iff B hne).mp hcov0
    rw [decode_pairMask13 hne]
    rw [uncoveredPairLines, Finset.mem_filter]
    constructor
    · simp [Finset.card_pair hne]
    · intro A hA hsub
      exact hnoA A hA (pair_subset_iff.mp hsub)
  · intro hx
    rw [uncoveredPairLines, Finset.mem_filter] at hx
    have hp2raw : x ∈ (Finset.univ : Finset (Fin 13)).powersetCard 2 := hx.1
    have hcard2 : x.card = 2 := by
      have : x ⊆ (Finset.univ : Finset (Fin 13)) ∧ x.card = 2 := by
        simpa using hp2raw
      exact this.2
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hcard2
    have hnoA : ∀ A ∈ B, ¬ (i ∈ A ∧ j ∈ A) := by
      intro A hA hboth
      exact hx.2 A hA (pair_subset_iff.mpr hboth)
    have hcov0 : coverCount (B.toList.map encode) (pairMask (i.val, j.val)) = 0 :=
      (coverCount_largeBlocks_eq_zero_iff B hij).mpr hnoA
    rw [Finset.mem_image]
    by_cases hlt : i.val < j.val
    · refine ⟨pairMask (i.val,j.val), ?_, ?_⟩
      · simpa using (mem_implicitPairBlocks_iff.mpr
          ⟨i.val,j.val,i.isLt,hlt,j.isLt,rfl,hcov0⟩)
      · exact decode_pairMask13 hij
    · have hgt : j.val < i.val := by
        have hneval : i.val ≠ j.val := by
          intro hv
          exact hij (Fin.ext hv)
        omega
      have hcov0swap : coverCount (B.toList.map encode) (pairMask (j.val, i.val)) = 0 := by
        unfold pairMask bit at hcov0 ⊢
        rwa [Nat.or_comm] at hcov0
      refine ⟨pairMask (j.val,i.val), ?_, ?_⟩
      · simpa using (mem_implicitPairBlocks_iff.mpr
          ⟨j.val,i.val,j.isLt,hgt,i.isLt,rfl,hcov0swap⟩)
      · have hneji : j ≠ i := fun h => hij h.symm
        rw [decode_pairMask13 hneji]
        exact Finset.pair_comm j i

#print axioms image_decode_implicitPairBlocks_largeMasks


/-- Final reconstruction theorem in exactly the format consumed by split/colour certificates:
the full exact-H4 family is the decoded `completeBlocks` family generated from its large
blocks. -/
theorem exactH4_completeBlocks_reconstruction
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L) :
    L = (completeBlocks 13 ((largeBlocks L).toList.map encode)).toFinset.image (decode 13) := by
  have hcomp :
      (completeBlocks 13 ((largeBlocks L).toList.map encode)).toFinset.image (decode 13) =
        largeBlocks L ∪ uncoveredPairLines (largeBlocks L) := by
    unfold completeBlocks
    rw [image_decode_toFinset_append, image_decode_largeMasks,
      image_decode_implicitPairBlocks_largeMasks]
  exact (exactH4_eq_largeBlocks_union_uncoveredPairLines h).trans hcomp.symm

#print axioms exactH4_completeBlocks_reconstruction


theorem map_symm_map_eq (e : Fin 13 ≃ Fin 13) (x : Finset (Fin 13)) :
    (x.map e.toEmbedding).map e.symm.toEmbedding = x := by
  ext v
  simp

theorem map_map_symm_eq (e : Fin 13 ≃ Fin 13) (x : Finset (Fin 13)) :
    (x.map e.symm.toEmbedding).map e.toEmbedding = x := by
  ext v
  simp

/-- Uncovered pair-lines are equivariant under vertex relabelling. -/
theorem uncoveredPairLines_image_equiv (e : Fin 13 ≃ Fin 13)
    (B : Finset (Finset (Fin 13))) :
    uncoveredPairLines (B.image (Finset.map e.toEmbedding)) =
      (uncoveredPairLines B).image (Finset.map e.toEmbedding) := by
  classical
  ext x
  constructor
  · intro hx
    rw [uncoveredPairLines, Finset.mem_filter] at hx
    let y := x.map e.symm.toEmbedding
    have hy2raw : y ∈ (Finset.univ : Finset (Fin 13)).powersetCard 2 := by
      have hx2 : x ∈ (Finset.univ : Finset (Fin 13)).powersetCard 2 := hx.1
      have hxcard : x.card = 2 := by
        have : x ⊆ (Finset.univ : Finset (Fin 13)) ∧ x.card = 2 := by simpa using hx2
        exact this.2
      have hycard : y.card = 2 := by
        dsimp [y]
        rw [Finset.card_map]
        exact hxcard
      simp [hycard]
    have hyunc : ∀ A ∈ B, ¬ y ⊆ A := by
      intro A hA hysub
      have hmapsub : y.map e.toEmbedding ⊆ A.map e.toEmbedding :=
        (Finset.map_subset_map).mpr hysub
      have hxeq : y.map e.toEmbedding = x := by
        dsimp [y]
        exact map_map_symm_eq e x
      rw [hxeq] at hmapsub
      exact hx.2 (A.map e.toEmbedding) (Finset.mem_image.mpr ⟨A,hA,rfl⟩) hmapsub
    apply Finset.mem_image.mpr
    refine ⟨y, ?_, ?_⟩
    · rw [uncoveredPairLines, Finset.mem_filter]
      exact ⟨hy2raw, hyunc⟩
    · dsimp [y]
      exact map_map_symm_eq e x
  · intro hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [uncoveredPairLines, Finset.mem_filter] at hy
    rw [uncoveredPairLines, Finset.mem_filter]
    constructor
    · have hy2 : y ∈ (Finset.univ : Finset (Fin 13)).powersetCard 2 := hy.1
      have hycard : y.card = 2 := by
        have : y ⊆ (Finset.univ : Finset (Fin 13)) ∧ y.card = 2 := by simpa using hy2
        exact this.2
      simp [Finset.card_map, hycard]
    · intro A' hA' hsub
      rw [Finset.mem_image] at hA'
      rcases hA' with ⟨A,hA,rfl⟩
      have hysub : y ⊆ A :=
        (Finset.map_subset_map (f := e.toEmbedding) (s₁ := y) (s₂ := A)).mp hsub
      exact hy.2 A hA hysub

#print axioms uncoveredPairLines_image_equiv


/-- Semantic pair-completion of a big-line family. -/
def semanticPairCompletion (B : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  B ∪ uncoveredPairLines B

/-- Semantic pair-completion commutes with vertex relabelling. -/
theorem semanticPairCompletion_image_equiv (e : Fin 13 ≃ Fin 13)
    (B : Finset (Finset (Fin 13))) :
    semanticPairCompletion (B.image (Finset.map e.toEmbedding)) =
      (semanticPairCompletion B).image (Finset.map e.toEmbedding) := by
  unfold semanticPairCompletion
  rw [uncoveredPairLines_image_equiv, Finset.image_union]

#print axioms semanticPairCompletion
#print axioms semanticPairCompletion_image_equiv


/-- Zero-cover reconstruction for an arbitrary mask list representing a big-line family;
the list order and duplicate removal are irrelevant.  The bound is part of catalogue validity
and is what lets every stored mask be normalized as `encode (decode 13 m)`. -/
theorem coverCount_maskList_eq_zero_iff
    (bs : List Nat) (B : Finset (Finset (Fin 13)))
    (hbound : ∀ m ∈ bs, m < 8192)
    (hrep : bs.toFinset.image (decode 13) = B)
    {i j : Fin 13} (hne : i ≠ j) :
    coverCount bs (pairMask (i.val, j.val)) = 0 ↔
      ∀ A ∈ B, ¬ (i ∈ A ∧ j ∈ A) := by
  unfold coverCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h A hA hcov
    have himg : A ∈ bs.toFinset.image (decode 13) := by
      rw [hrep]
      exact hA
    rw [Finset.mem_image] at himg
    rcases himg with ⟨m, hmfin, hd⟩
    have hm : m ∈ bs := by simpa using hmfin
    have hlt : m < 8192 := hbound m hm
    have hmenc : encode (decode 13 m) = m := encode_decode hlt
    have hmA : m = encode A := by
      rw [← hmenc, hd]
    have hcover : covers (encode A) (pairMask (i.val, j.val)) = true :=
      (covers_encode_pairMask13 hne).mpr hcov
    rw [hmA] at hm
    exact h (encode A) hm hcover
  · intro h m hm hcover
    have hmfin : m ∈ bs.toFinset := by simpa using hm
    have hdec : decode 13 m ∈ B := by
      rw [← hrep]
      exact Finset.mem_image.mpr ⟨m, hmfin, rfl⟩
    have hlt : m < 8192 := hbound m hm
    have hmenc : encode (decode 13 m) = m := encode_decode hlt
    have hcoverdec : covers (encode (decode 13 m)) (pairMask (i.val, j.val)) = true := by
      rw [hmenc]
      exact hcover
    have hcov := (covers_encode_pairMask13 hne).mp hcoverdec
    exact h (decode 13 m) hdec hcov

#print axioms coverCount_maskList_eq_zero_iff


/-- Implicit pair lines computed from any valid mask representation are exactly the
semantic uncovered pair-lines. -/
theorem image_decode_implicitPairBlocks_maskList
    (bs : List Nat) (B : Finset (Finset (Fin 13)))
    (hbound : ∀ m ∈ bs, m < 8192)
    (hrep : bs.toFinset.image (decode 13) = B) :
    ((implicitPairBlocks 13 bs).toFinset.image (decode 13)) =
      uncoveredPairLines B := by
  classical
  ext x
  constructor
  · intro hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨m, hm, rfl⟩
    have hm' : m ∈ implicitPairBlocks 13 bs := by simpa using hm
    rw [mem_implicitPairBlocks_iff] at hm'
    rcases hm' with ⟨i,j,hin,hij,hjn,rfl,hcov0⟩
    let fi : Fin 13 := ⟨i,hin⟩
    let fj : Fin 13 := ⟨j,hjn⟩
    have hne : fi ≠ fj := by
      intro h
      have : i = j := congrArg Fin.val h
      omega
    have hnoA : ∀ A ∈ B, ¬ (fi ∈ A ∧ fj ∈ A) :=
      (coverCount_maskList_eq_zero_iff bs B hbound hrep hne).mp hcov0
    rw [decode_pairMask13 hne]
    rw [uncoveredPairLines, Finset.mem_filter]
    constructor
    · simp [Finset.card_pair hne]
    · intro A hA hsub
      exact hnoA A hA (pair_subset_iff.mp hsub)
  · intro hx
    rw [uncoveredPairLines, Finset.mem_filter] at hx
    have hp2raw : x ∈ (Finset.univ : Finset (Fin 13)).powersetCard 2 := hx.1
    have hcard2 : x.card = 2 := by
      have : x ⊆ (Finset.univ : Finset (Fin 13)) ∧ x.card = 2 := by
        simpa using hp2raw
      exact this.2
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hcard2
    have hnoA : ∀ A ∈ B, ¬ (i ∈ A ∧ j ∈ A) := by
      intro A hA hboth
      exact hx.2 A hA (pair_subset_iff.mpr hboth)
    have hcov0 : coverCount bs (pairMask (i.val, j.val)) = 0 :=
      (coverCount_maskList_eq_zero_iff bs B hbound hrep hij).mpr hnoA
    rw [Finset.mem_image]
    by_cases hlt : i.val < j.val
    · refine ⟨pairMask (i.val,j.val), ?_, ?_⟩
      · simpa using (mem_implicitPairBlocks_iff.mpr
          ⟨i.val,j.val,i.isLt,hlt,j.isLt,rfl,hcov0⟩)
      · exact decode_pairMask13 hij
    · have hgt : j.val < i.val := by
        have hneval : i.val ≠ j.val := by
          intro hv
          exact hij (Fin.ext hv)
        omega
      have hcov0swap : coverCount bs (pairMask (j.val, i.val)) = 0 := by
        unfold pairMask bit at hcov0 ⊢
        rwa [Nat.or_comm] at hcov0
      refine ⟨pairMask (j.val,i.val), ?_, ?_⟩
      · simpa using (mem_implicitPairBlocks_iff.mpr
          ⟨j.val,i.val,j.isLt,hgt,i.isLt,rfl,hcov0swap⟩)
      · have hneji : j ≠ i := fun h => hij h.symm
        rw [decode_pairMask13 hneji]
        exact Finset.pair_comm j i

/-- The decoded computational completion of any valid mask representation is exactly the
semantic pair-completion. -/
theorem image_decode_completeBlocks_maskList
    (bs : List Nat) (B : Finset (Finset (Fin 13)))
    (hbound : ∀ m ∈ bs, m < 8192)
    (hrep : bs.toFinset.image (decode 13) = B) :
    (completeBlocks 13 bs).toFinset.image (decode 13) = semanticPairCompletion B := by
  unfold completeBlocks semanticPairCompletion
  rw [image_decode_toFinset_append]
  have hlarge : bs.toFinset.image (decode 13) = B := hrep
  rw [hlarge, image_decode_implicitPairBlocks_maskList bs B hbound hrep]

#print axioms image_decode_implicitPairBlocks_maskList
#print axioms image_decode_completeBlocks_maskList

#print axioms decode_pairMask13

end ExactH4CompletionReconstruction
