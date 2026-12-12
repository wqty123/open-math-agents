import E19m.Mod
import E19m.TerminalCompute
import E19m.SplitCompute

/-!
Soundness bridge for packed colour-certificate rows.  The Hindman permutation and
split inequalities are search devices only: once a complete list of block masks and
its thirteen colour classes are kernel-checked, the resulting proper colouring is
valid independently of how it was found.
-/

open Finset E19Atomic E19AtomicMask

namespace E19Split

theorem mem_colorGroups_of_mem {blocks : List Nat} {packed a : Nat}
    (ha : a ∈ blocks) (hc : ∀ bp ∈ blocks.zipIdx, colorAt packed bp.2 < 13) :
    ∃ g ∈ colorGroups blocks packed, a ∈ g := by
  obtain ⟨bp,hbp,hbe⟩ := mem_zipIdx_of_mem ha
  subst a
  let c := colorAt packed bp.2
  have hc13 : c < 13 := hc bp hbp
  have hm : bp.1 ∈ (blocks.zipIdx.filterMap fun bq =>
      if colorAt packed bq.2 = c then some bq.1 else none) := by
    rw [List.mem_filterMap]
    refine ⟨bp,hbp,?_⟩
    simp [c]
  refine ⟨blocks.zipIdx.filterMap (fun bq =>
      if colorAt packed bq.2 = c then some bq.1 else none), ?_, hm⟩
  rw [colorGroups,List.mem_map]
  exact ⟨c,List.mem_range.mpr hc13,rfl⟩

/-- A packed thirteen-colour certificate yields a proper colouring of the decoded
block family.  No pair-completion or split positional condition is needed here:
the certificate already contains every line whose colouring is being certified. -/
theorem colorCertificate_sound {blocks : List Nat} {packed : Nat}
    (hrow : colorCertificateOK 13 blocks packed = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ blocks.toFinset.image (decode 13) →
      B ∈ blocks.toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  simp only [colorCertificateOK,blocksBoundOK,colorBoundOK,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq] at hrow
  obtain ⟨⟨hbnd,hdisj0⟩,hcolor⟩ := hrow
  simp only [disjointGroupsOK,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hdisj0
  let groups := colorGroups blocks packed
  have hdisj : ∀ g ∈ groups, ∀ a ∈ g, ∀ b ∈ g, a = b ∨ (a &&& b) = 0 := by
    simpa [groups] using hdisj0
  have covered (A : Finset (Fin 13))
      (hA : A ∈ blocks.toFinset.image (decode 13)) :
      ∃ g ∈ groups, encode A ∈ g := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hA
    have huL : u ∈ blocks := List.mem_toFinset.mp hu
    have huB : u < 2^13 := hbnd u huL
    obtain ⟨g,hg,hmem⟩ := mem_colorGroups_of_mem huL hcolor
    rw [encode_decode huB]
    exact ⟨g,hg,hmem⟩
  let c (A : Finset (Fin 13)) : Fin 13 :=
    if h : A ∈ blocks.toFinset.image (decode 13) then
      ⟨groups.idxOf (Classical.choose (covered A h)),
        by
          have spec := Classical.choose_spec (covered A h)
          have hi := List.idxOf_lt_length_iff.mpr spec.1
          simpa [groups,colorGroups] using hi⟩
    else ⟨0,by omega⟩
  refine ⟨c,?_⟩
  intro A B hA hB hne hmeet
  simp only [c,dif_pos hA,dif_pos hB]
  intro heq
  have idx : groups.idxOf (Classical.choose (covered A hA)) =
      groups.idxOf (Classical.choose (covered B hB)) := congrArg Fin.val heq
  have specA := Classical.choose_spec (covered A hA)
  have specB := Classical.choose_spec (covered B hB)
  have same : Classical.choose (covered A hA) = Classical.choose (covered B hB) := by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr specA.1),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr specB.1)]
    simp only [idx]
  have z := hdisj _ specA.1 _ specA.2 _ (same ▸ specB.2)
  exact z.elim (fun hbit => hne (encode_injective hbit))
    (fun hdij => (inter_nonzero_iff A B).mpr hmeet hdij)

end E19Split


namespace E19Split

/-- Transport a checked canonical-row colouring to an actual large-block family.
`F` is the family of large lines; the canonical row stores only its large masks,
while the certificate colours their pair completion. -/
theorem color_of_certificate_transport {large : List Nat} {packed : Nat}
    (e : Fin 13 ≃ Fin 13) (F : Finset (Finset (Fin 13)))
    (hrow : colorCertificateOK 13 (completeBlocks 13 large) packed = true)
    (htrans : F = (large.toFinset.image (decode 13)).image
      (Finset.map e.toEmbedding)) :
    ∃ cl : F → Fin 13, ∀ A B : F, A ≠ B →
      (A.val ∩ B.val).Nonempty → cl A ≠ cl B := by
  classical
  obtain ⟨c0,hproper⟩ := colorCertificate_sound hrow
  have pre_mem {A : Finset (Fin 13)} (hA : A ∈ F) :
      A.map e.symm.toEmbedding ∈
        (completeBlocks 13 large).toFinset.image (decode 13) := by
    have him : A ∈ (large.toFinset.image (decode 13)).image
        (Finset.map e.toEmbedding) := by
      rwa [htrans] at hA
    obtain ⟨a0,ha0,rfl⟩ := mem_image.mp him
    have hback : (a0.map e.toEmbedding).map e.symm.toEmbedding = a0 := by
      ext x
      simp [Finset.mem_map]
    rw [hback]
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha0
    refine mem_image_of_mem _ ?_
    exact List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_toFinset.mp hu))
  refine ⟨fun A => c0 (A.val.map e.symm.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hmeetpre : ((A.val.map e.symm.toEmbedding) ∩
      (B.val.map e.symm.toEmbedding)).Nonempty := by
    rw [← Finset.map_inter]
    exact hmeet.map
  exact hproper _ _ (pre_mem A.property) (pre_mem B.property)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h))) hmeetpre

end E19Split


namespace E19Split

/-- Transport a checked colouring certificate when the certificate's whole decoded
block family is exactly the target family up to a vertex permutation. -/
theorem color_of_certificate_blocks_transport {blocks : List Nat} {packed : Nat}
    (e : Fin 13 ≃ Fin 13) (F : Finset (Finset (Fin 13)))
    (hrow : colorCertificateOK 13 blocks packed = true)
    (htrans : F = (blocks.toFinset.image (decode 13)).image
      (Finset.map e.toEmbedding)) :
    ∃ cl : F → Fin 13, ∀ A B : F, A ≠ B →
      (A.val ∩ B.val).Nonempty → cl A ≠ cl B := by
  classical
  obtain ⟨c0,hproper⟩ := colorCertificate_sound hrow
  have pre_mem {A : Finset (Fin 13)} (hA : A ∈ F) :
      A.map e.symm.toEmbedding ∈ blocks.toFinset.image (decode 13) := by
    have him : A ∈ (blocks.toFinset.image (decode 13)).image
        (Finset.map e.toEmbedding) := by
      rwa [htrans] at hA
    obtain ⟨a0,ha0,rfl⟩ := mem_image.mp him
    have hback : (a0.map e.toEmbedding).map e.symm.toEmbedding = a0 := by
      ext x
      simp
    rwa [hback]
  refine ⟨fun A => c0 (A.val.map e.symm.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hmeetpre : ((A.val.map e.symm.toEmbedding) ∩
      (B.val.map e.symm.toEmbedding)).Nonempty := by
    rw [← Finset.map_inter]
    exact hmeet.map
  exact hproper _ _ (pre_mem A.property) (pre_mem B.property)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h))) hmeetpre

end E19Split
