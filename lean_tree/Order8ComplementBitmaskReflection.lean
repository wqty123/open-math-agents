import Order8CandidateReindexing
import Order8ComplementCensusOutcome

/-!
# Bitmask reflection primitives for the order-eight complement census

This file decodes upper-triangular edge bitmasks in the fixed lexicographic order
`(0,1),(0,2),...,(6,7)`.  It is the first semantic layer consumed by the compressed
complement-census certificate.
-/

namespace Order8ComplementBitmask

open Order8BitDFS Order8CriticalCensus

/-- Lexicographically ordered unordered vertex pairs. -/
def pairList28 : List (Fin 8 × Fin 8) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,3), (2,4), (2,5), (2,6), (2,7), (3,4), (3,5), (3,6), (3,7), (4,5), (4,6), (4,7), (5,6), (5,7), (6,7)]

theorem pairList28_length : pairList28.length = 28 := rfl

def pairAt (p : Nat) : Fin 8 × Fin 8 :=
  pairList28.getD p (0,1)

/-- Endpoints match in either orientation. -/
def endpointMatch (uv : Fin 8 × Fin 8) (u v : Fin 8) : Bool :=
  (uv.1 == u && uv.2 == v) || (uv.1 == v && uv.2 == u)

theorem endpointMatch_symm (uv : Fin 8 × Fin 8) (u v : Fin 8) :
    endpointMatch uv u v = endpointMatch uv v u := by
  cases a : uv.1 == u <;> cases b : uv.2 == v <;> cases c : uv.1 == v <;> cases d : uv.2 == u <;> simp [endpointMatch,a,b,c,d]

/-- Executable adjacency lookup in an upper-triangular edge mask. -/
def maskAdj (emask : Nat) (u v : Fin 8) : Bool :=
  (List.range 28).any fun p =>
    emask.testBit p && endpointMatch (pairAt p) u v

theorem maskAdj_symm (emask : Nat) (u v : Fin 8) :
    maskAdj emask u v = maskAdj emask v u := by
  simp [maskAdj, endpointMatch_symm]

/-- Simple graph represented by an upper-triangular edge bitmask. -/
def graphOfMask (emask : Nat) : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ maskAdj emask u v = true
  symm := ⟨fun u v h => by
    exact ⟨h.1.symm, by simpa [maskAdj_symm emask v u] using h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- Vertices encoded by the low eight bits of a mask. -/
def finsetOfMask8 (vm : Nat) : Finset (Fin 8) :=
  Finset.univ.filter fun v => vm.testBit v.val

theorem mem_finsetOfMask8 (vm : Nat) (v : Fin 8) :
    v ∈ finsetOfMask8 vm ↔ vm.testBit v.val = true := by
  simp [finsetOfMask8]

/-- Popcount of the low eight bits is the decoded finset cardinal. -/
theorem popcount8_eq_card_finsetOfMask8 (vm : Nat) :
    popcount8 vm = (finsetOfMask8 vm).card := by
  unfold popcount8 finsetOfMask8
  repeat rw [bitNat_apply]
  rw [Finset.card_eq_sum_ite (Finset.subset_univ _)]
  rw [Fin.sum_univ_def]
  simp [List.finRange]
  omega

/-- One edge position is compatible with independence of `vm`: if both endpoints are in the
vertex mask, the edge bit must be absent. -/
def independentPairOk (emask vm : Nat) (p : Nat) : Bool :=
  let uv := pairAt p
  if vm.testBit uv.1.val && vm.testBit uv.2.val then !(emask.testBit p) else true

/-- Executable independent-six witness validator. -/
def independent6MaskOk (emask vm : Nat) : Bool :=
  (popcount8 vm == 6) &&
    (List.range 28).all fun p => independentPairOk emask vm p

#print axioms popcount8_eq_card_finsetOfMask8

theorem endpointBits_of_endpointMatch {uv : Fin 8 × Fin 8} {u v : Fin 8} {vm : Nat}
    (hm : endpointMatch uv u v = true)
    (hu : vm.testBit u.val = true) (hv : vm.testBit v.val = true) :
    vm.testBit uv.1.val = true ∧ vm.testBit uv.2.val = true := by
  unfold endpointMatch at hm
  simp at hm
  rcases hm with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · subst h1
    subst h2
    exact ⟨hu,hv⟩
  · subst h1
    subst h2
    exact ⟨hv,hu⟩

/-- Soundness of the executable independent-six bitmask witness. -/
theorem independent6MaskOk_sound (emask vm : Nat)
    (hvalid : independent6MaskOk emask vm = true) :
    (finsetOfMask8 vm).card = 6 ∧
      ∀ u ∈ finsetOfMask8 vm, ∀ v ∈ finsetOfMask8 vm, u ≠ v →
        ¬ (graphOfMask emask).Adj u v := by
  unfold independent6MaskOk at hvalid
  cases hpc : (popcount8 vm == 6) <;> cases hall : ((List.range 28).all fun p => independentPairOk emask vm p) <;> simp [hpc,hall] at hvalid
  constructor
  · rw [← popcount8_eq_card_finsetOfMask8 vm]
    exact beq_iff_eq.mp hpc
  · intro u hu v hv hne hadj
    have huBit : vm.testBit u.val = true := (mem_finsetOfMask8 vm u).mp hu
    have hvBit : vm.testBit v.val = true := (mem_finsetOfMask8 vm v).mp hv
    have hm := hadj.2
    unfold maskAdj at hm
    rw [List.any_eq_true] at hm
    rcases hm with ⟨p,hprange,hcond⟩
    have hpvalid : independentPairOk emask vm p = true :=
      (List.all_eq_true.mp hall) p hprange
    cases hebit : emask.testBit p <;> cases hmatch : endpointMatch (pairAt p) u v <;> simp [hebit,hmatch] at hcond
    have hbits := endpointBits_of_endpointMatch (vm := vm) hmatch huBit hvBit
    simp [independentPairOk,hbits.1,hbits.2,hebit] at hpvalid

#print axioms independent6MaskOk_sound

/-- Every distinct unordered pair occurs at one of the 28 lexicographic edge positions. -/
theorem pairList_complete_fin (u v : Fin 8) (hne : u ≠ v) :
    ∃ p : Fin 28, endpointMatch (pairAt p.val) u v = true := by
  fin_cases u <;> fin_cases v <;> simp at hne ⊢ <;> decide

#print axioms pairList_complete_fin

/-- One edge position is compatible with cliqueness of `vm`: if both endpoints are in the
vertex mask, the edge bit must be present. -/
def cliquePairOk (emask vm : Nat) (p : Nat) : Bool :=
  let uv := pairAt p
  if vm.testBit uv.1.val && vm.testBit uv.2.val then emask.testBit p else true

/-- Executable clique-mask validator. -/
def cliqueMaskOk (emask vm : Nat) : Bool :=
  (List.range 28).all fun p => cliquePairOk emask vm p

/-- Soundness of the executable clique bitmask witness. -/
theorem cliqueMaskOk_sound (emask vm : Nat)
    (hvalid : cliqueMaskOk emask vm = true) :
    ∀ u ∈ finsetOfMask8 vm, ∀ v ∈ finsetOfMask8 vm, u ≠ v →
      (graphOfMask emask).Adj u v := by
  intro u hu v hv hne
  have huBit : vm.testBit u.val = true := (mem_finsetOfMask8 vm u).mp hu
  have hvBit : vm.testBit v.val = true := (mem_finsetOfMask8 vm v).mp hv
  obtain ⟨p,hp⟩ := pairList_complete_fin u v hne
  have hpvalid : cliquePairOk emask vm p.val = true :=
    (List.all_eq_true.mp hvalid) p.val (List.mem_range.mpr p.isLt)
  have hbits := endpointBits_of_endpointMatch (vm := vm) hp huBit hvBit
  have hebit : emask.testBit p.val = true := by
    cases hb : emask.testBit p.val
    · simp [cliquePairOk,hbits.1,hbits.2,hb] at hpvalid
    · rfl
  constructor
  · exact hne
  · unfold maskAdj
    rw [List.any_eq_true]
    exact ⟨p.val,List.mem_range.mpr p.isLt,by simp [hebit,hp]⟩

#print axioms cliqueMaskOk_sound

/-- Executable five-clique-cover witness validator.  The five cliques are arbitrary vertex
masks; empty masks are allowed and correspond to unused color classes. -/
def cover5MasksOk (emask : Nat) (cms : List Nat) : Bool :=
  (cms.length == 5) &&
    (cms.all fun cm => cliqueMaskOk emask cm) &&
      (List.range 8).all fun v => cms.any fun cm => cm.testBit v

/-- Decode five clique vertex masks as an indexed finset cover. -/
def finsetCoverOfMaskList (cms : List Nat) : Fin 5 → Finset (Fin 8) :=
  fun i => finsetOfMask8 (cms.getD i.val 0)

/-- Soundness of the executable five-clique-cover bitmask witness. -/
theorem cover5MasksOk_sound (emask : Nat) (cms : List Nat)
    (hvalid : cover5MasksOk emask cms = true) :
    (∀ v : Fin 8, ∃ i : Fin 5, v ∈ finsetCoverOfMaskList cms i) ∧
      ∀ i : Fin 5, ∀ u ∈ finsetCoverOfMaskList cms i, ∀ v ∈ finsetCoverOfMaskList cms i,
        u ≠ v → (graphOfMask emask).Adj u v := by
  unfold cover5MasksOk at hvalid
  cases hlenb : (cms.length == 5) <;>
    cases hclb : (cms.all fun cm => cliqueMaskOk emask cm) <;>
    cases hcvb : ((List.range 8).all fun v => cms.any fun cm => cm.testBit v) <;>
    simp [hlenb,hclb,hcvb] at hvalid
  have hlen : cms.length = 5 := beq_iff_eq.mp hlenb
  constructor
  · intro v
    have hv8 : v.val ∈ List.range 8 := List.mem_range.mpr v.isLt
    have hvany : (cms.any fun cm => cm.testBit v.val) = true :=
      (List.all_eq_true.mp hcvb) v.val hv8
    rw [List.any_eq_true] at hvany
    rcases hvany with ⟨cm,hcmem,hbit⟩
    rw [List.mem_iff_getElem] at hcmem
    rcases hcmem with ⟨idx,hidxlt,hidxeq⟩
    have hidx5 : idx < 5 := by omega
    refine ⟨⟨idx,hidx5⟩,?_⟩
    change v ∈ finsetOfMask8 (cms.getD idx 0)
    rw [mem_finsetOfMask8]
    have hd : cms.getD idx 0 = cm := by
      rw [List.getD_eq_getElem cms 0 hidxlt]
      exact hidxeq
    rw [hd]
    exact hbit
  · intro i u hu v hv hne
    have hiLT : i.val < cms.length := by omega
    have hmem : cms.getD i.val 0 ∈ cms := by
      rw [List.getD_eq_getElem cms 0 hiLT]
      exact List.getElem_mem hiLT
    have hcliquevalid : cliqueMaskOk emask (cms.getD i.val 0) = true :=
      (List.all_eq_true.mp hclb) _ hmem
    exact cliqueMaskOk_sound emask (cms.getD i.val 0) hcliquevalid u hu v hv hne

#print axioms cover5MasksOk_sound

/-- A packed permutation is eight base-8 digits in the low 32 bits. -/
def permValid (perm : Nat) : Bool :=
  ((List.range 8).all fun v => decide (nib perm v < 8)) &&
    (List.range 8).all fun a =>
      (List.range 8).all fun b =>
        if a < b then nib perm a != nib perm b else true

theorem permValid_sound (perm : Nat) (hvalid : permValid perm = true) :
    (∀ v : Fin 8, nib perm v.val < 8) ∧
      ∀ a b : Fin 8, a ≠ b → nib perm a.val ≠ nib perm b.val := by
  unfold permValid at hvalid
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hvalid
  obtain ⟨hbounds,hdist⟩ := hvalid
  constructor
  · intro v
    exact of_decide_eq_true (hbounds v.val v.isLt)
  · intro a b hab
    by_contra heq
    have hvalne : a.val ≠ b.val := by
      intro h
      exact hab (Fin.ext h)
    cases lt_or_gt_of_ne hvalne with
    | inl hlt =>
        have hbval := (hdist a.val a.isLt) b.val b.isLt
        rw [if_pos hlt] at hbval
        exact (bne_iff_ne.mp hbval) heq
    | inr hgt =>
        have hbval := (hdist b.val b.isLt) a.val a.isLt
        rw [if_pos hgt] at hbval
        exact (bne_iff_ne.mp hbval) heq.symm

#print axioms permValid_sound

/-- Interpret one packed permutation digit as a `Fin 8`; validity later removes the modulo. -/
def permFin (perm : Nat) (v : Fin 8) : Fin 8 :=
  ⟨nib perm v.val % 8, Nat.mod_lt _ (by decide)⟩

theorem permFin_val_of_permValid (perm : Nat) (hvalid : permValid perm = true) (v : Fin 8) :
    (permFin perm v).val = nib perm v.val := by
  exact Nat.mod_eq_of_lt ((permValid_sound perm hvalid).1 v)

/-- Executable canonical-permutation isomorphism validator. -/
def canonicalIsoMaskOk (emask perm : Nat) : Bool :=
  permValid perm &&
    (List.range 28).all fun p =>
      let uv := pairAt p
      emask.testBit p == canonicalComplementAdj (permFin perm uv.1) (permFin perm uv.2)

#print axioms canonicalIsoMaskOk

theorem canonicalComplementAdj_endpoint_eq_of_match
    (perm : Nat) {uv : Fin 8 × Fin 8} {u v : Fin 8}
    (hm : endpointMatch uv u v = true) :
    canonicalComplementAdj (permFin perm uv.1) (permFin perm uv.2) =
      canonicalComplementAdj (permFin perm u) (permFin perm v) := by
  unfold endpointMatch at hm
  simp at hm
  rcases hm with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · subst h1
    subst h2
    rfl
  · subst h1
    subst h2
    exact canonicalComplementAdj_symm _ _

/-- Soundness of the executable canonical-permutation witness. -/
theorem canonicalIsoMaskOk_sound (emask perm : Nat)
    (hvalid : canonicalIsoMaskOk emask perm = true) :
    ∃ π : Fin 8 ≃ Fin 8, ∀ i j : Fin 8, i ≠ j →
      ((graphOfMask emask).Adj i j ↔ canonicalComplementAdj (π i) (π j) = true) := by
  unfold canonicalIsoMaskOk at hvalid
  cases hpv : permValid perm <;>
    cases hiso : ((List.range 28).all fun p =>
      let uv := pairAt p
      emask.testBit p == canonicalComplementAdj (permFin perm uv.1) (permFin perm uv.2)) <;>
    simp [hpv,hiso] at hvalid
  have hperm := permValid_sound perm hpv
  let f : Fin 8 → Fin 8 := permFin perm
  have hfval : ∀ v : Fin 8, (f v).val = nib perm v.val := by
    intro v
    exact permFin_val_of_permValid perm hpv v
  have hinj : Function.Injective f := by
    intro a b hfab
    by_contra hne
    have hnibne := hperm.2 a b hne
    have hnibeq : nib perm a.val = nib perm b.val := by
      rw [← hfval a, ← hfval b]
      exact congrArg Fin.val hfab
    exact hnibne hnibeq
  let π : Fin 8 ≃ Fin 8 := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hinj)
  refine ⟨π,?_⟩
  intro i j hij
  constructor
  · intro hadj
    have hm := hadj.2
    unfold maskAdj at hm
    rw [List.any_eq_true] at hm
    rcases hm with ⟨p,hprange,hcond⟩
    cases hebit : emask.testBit p <;> cases hmatch : endpointMatch (pairAt p) i j <;> simp [hebit,hmatch] at hcond
    have hpiso : (emask.testBit p ==
        canonicalComplementAdj (permFin perm (pairAt p).1) (permFin perm (pairAt p).2)) = true :=
      (List.all_eq_true.mp hiso) p hprange
    have heq := beq_iff_eq.mp hpiso
    rw [hebit] at heq
    have hcanonEndpoints : canonicalComplementAdj (permFin perm (pairAt p).1) (permFin perm (pairAt p).2) = true :=
      heq.symm
    have htransport := canonicalComplementAdj_endpoint_eq_of_match perm hmatch
    rw [htransport] at hcanonEndpoints
    exact hcanonEndpoints
  · intro hcanon
    obtain ⟨p,hp⟩ := pairList_complete_fin i j hij
    have hpiso : (emask.testBit p.val ==
        canonicalComplementAdj (permFin perm (pairAt p.val).1) (permFin perm (pairAt p.val).2)) = true :=
      (List.all_eq_true.mp hiso) p.val (List.mem_range.mpr p.isLt)
    have heq := beq_iff_eq.mp hpiso
    have htransport := canonicalComplementAdj_endpoint_eq_of_match perm hp
    rw [htransport] at heq
    have hebit : emask.testBit p.val = true := by
      rw [heq]
      exact hcanon
    constructor
    · exact hij
    · unfold maskAdj
      rw [List.any_eq_true]
      exact ⟨p.val,List.mem_range.mpr p.isLt,by simp [hebit,hp]⟩

#print axioms canonicalIsoMaskOk_sound

/-- Transport an independent-six bitmask witness into the census outcome, given that the mask
represents the complement of the primal graph. -/
def criticalOutcome_independent6_of_mask
    (G : SimpleGraph (Fin 8)) (emask vm : Nat)
    (hmask : ∀ u v : Fin 8, (graphOfMask emask).Adj u v ↔ Gᶜ.Adj u v)
    (hvalid : independent6MaskOk emask vm = true) :
    CriticalComplementOutcome G := by
  have h := independent6MaskOk_sound emask vm hvalid
  refine CriticalComplementOutcome.independent6 (finsetOfMask8 vm) h.1 ?_
  intro u hu v hv hne
  exact fun hgc => h.2 u hu v hv hne ((hmask u v).mpr hgc)

/-- Transport a five-clique-cover bitmask witness into the census outcome, given that the
mask represents the complement of the primal graph. -/
def criticalOutcome_cover5_of_mask
    (G : SimpleGraph (Fin 8)) (emask : Nat) (cms : List Nat)
    (hmask : ∀ u v : Fin 8, (graphOfMask emask).Adj u v ↔ Gᶜ.Adj u v)
    (hvalid : cover5MasksOk emask cms = true) :
    CriticalComplementOutcome G := by
  have h := cover5MasksOk_sound emask cms hvalid
  refine CriticalComplementOutcome.cover5 (finsetCoverOfMaskList cms) h.1 ?_
  intro i u hu v hv hne
  exact (hmask u v).mp (h.2 i u hu v hv hne)

/-- Transport a canonical-permutation bitmask witness into the census outcome, given that the
mask represents the complement of the primal graph. -/
noncomputable def criticalOutcome_canonical_of_mask
    (G : SimpleGraph (Fin 8)) (emask perm : Nat)
    (hmask : ∀ u v : Fin 8, (graphOfMask emask).Adj u v ↔ Gᶜ.Adj u v)
    (hvalid : canonicalIsoMaskOk emask perm = true) :
    CriticalComplementOutcome G := by
  have hex := canonicalIsoMaskOk_sound emask perm hvalid
  let π := Classical.choose hex
  have hπ := Classical.choose_spec hex
  refine CriticalComplementOutcome.canonical π ?_
  intro i j hne
  exact (hmask i j).symm.trans (hπ i j hne)

#print axioms criticalOutcome_independent6_of_mask
#print axioms criticalOutcome_cover5_of_mask
#print axioms criticalOutcome_canonical_of_mask

end Order8ComplementBitmask
