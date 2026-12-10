import PackedPermPuncturedEquiv
import E19m.Bridge

/-!
Semantic interpretation of packed row permutations.

The split-certificate checker stores a permutation as packed five-bit positions.  This file
connects that computational encoding to the existing semantic `posEquiv` machinery.
-/

namespace PackedPermSemantics

open Finset
open scoped Classical
open SplitCert
open E19Atomic
open E19AtomicMask

theorem packedPermOK_spec {n w : Nat} (h : packedPermOK n w = true) :
    (∀ i < n, packedPermPos w i < n) ∧
    (∀ i < n, ∀ j < n, packedPermPos w i = packedPermPos w j → i = j) := by
  simp only [packedPermOK, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true] at h
  refine ⟨fun i hi => (h i hi).1, fun i hi j hj hij => ?_⟩
  rcases (h i hi).2 j hj with e | e
  · exact e
  · exact False.elim (e hij)

theorem permOK_of_packedPermOK {n w : Nat} (h : packedPermOK n w = true) :
    permOK n w = true := by
  obtain ⟨hbound, hinj⟩ := packedPermOK_spec h
  simp only [permOK, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  intro i hi
  have hpi : packedPermPos w i < n := hbound i hi
  refine ⟨hpi, ?_⟩
  intro j hj
  by_cases hij : i = j
  · exact Or.inl hij
  · right
    intro hp
    exact hij (hinj i hi j hj hp)

/-- Semantic permutation encoded by a valid packed row permutation. -/
noncomputable def packedEquiv {n : Nat} (hn : 0 < n) {w : Nat}
    (h : packedPermOK n w = true) : Fin n ≃ Fin n :=
  posEquiv hn (permOK_of_packedPermOK h)

theorem packedEquiv_val {n : Nat} (hn : 0 < n) {w : Nat}
    (h : packedPermOK n w = true) (i : Fin n) :
    (packedEquiv hn h i).val = packedPermPos w i.val := by
  exact posFun_val hn (permOK_of_packedPermOK h) i

theorem find_getD_spec {p : Nat → Bool} :
    ∀ xs : List Nat, (∃ x ∈ xs, p x = true) →
      p ((xs.find? p).getD 0) = true ∧ (xs.find? p).getD 0 ∈ xs
  | [], h => by
      rcases h with ⟨x,hx,_⟩
      simp at hx
  | a :: xs, h => by
      unfold List.find?
      by_cases hp : p a = true
      · simp only [hp]
        constructor
        · exact hp
        · simp
      · simp only [hp]
        have hxs : ∃ x ∈ xs, p x = true := by
          rcases h with ⟨x,hx,hpx⟩
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact False.elim (hp hpx)
          · exact ⟨x,hx,hpx⟩
        have ih := find_getD_spec (p := p) xs hxs
        constructor
        · exact ih.1
        · simp [ih.2]

theorem exists_packed_pos_eq_of_perm {w : Nat} (h : packedPermOK 13 w = true) :
    ∃ v < 13, packedPermPos w v = 12 := by
  let σ := packedEquiv (by omega : 0 < 13) h
  let vf : Fin 13 := σ.symm ⟨12, by omega⟩
  refine ⟨vf.val, vf.isLt, ?_⟩
  have hv : σ vf = ⟨12, by omega⟩ := by
    change σ (σ.symm ⟨12, by omega⟩) = ⟨12, by omega⟩
    simp
  have hvval := congrArg Fin.val hv
  rw [packedEquiv_val (by omega : 0 < 13) h vf] at hvval
  exact hvval

theorem missingVertexOfPackedPerm_spec {w : Nat} (h : packedPermOK 13 w = true) :
    missingVertexOfPackedPerm w < 13 ∧
    packedPermPos w (missingVertexOfPackedPerm w) = 12 := by
  unfold missingVertexOfPackedPerm
  have hex := exists_packed_pos_eq_of_perm h
  have spec := find_getD_spec (p := fun v => decide (packedPermPos w v = 12)) (List.range 13) (by
    rcases hex with ⟨v,hv,hp⟩
    exact ⟨v, List.mem_range.mpr hv, by simp [hp]⟩)
  constructor
  · exact List.mem_range.mp spec.2
  · exact of_decide_eq_true spec.1


theorem decode13_relabelMask_eq_map_packedEquiv {w : Nat}
    (h : packedPermOK 13 w = true) (b : Nat) :
    decode 13 (relabelMaskByPackedPerm w b) =
      (decode 13 b).map (packedEquiv (by omega : 0 < 13) h).toEmbedding := by
  change decode 13 (applyMaskPos 13 w b) = _
  exact decode_applyMaskPos (by omega : 0 < 13) (permOK_of_packedPermOK h) b


/-- Puncturing the decoded target block and passing through the finite `Fin 12` coordinate
is exactly decoding the packed-permutation-relabelled mask at width twelve.  Bits sent to the
reserved coordinate `12` are simply outside `decode 12`, so no separate avoidance hypothesis is
needed here. -/
theorem puncture_decode13_map_puncturedEquiv_eq_decode12_relabel
    {w : Nat} (hperm : packedPermOK 13 w = true) (b : Nat) :
    let v0 : Fin 13 := ⟨missingVertexOfPackedPerm w, (missingVertexOfPackedPerm_spec hperm).1⟩
    let σ : Fin 13 ≃ Fin 13 := packedEquiv (by omega : 0 < 13) hperm
    have hnew : σ v0 = 12 := by
      apply Fin.ext
      rw [packedEquiv_val (by omega : 0 < 13) hperm v0]
      exact (missingVertexOfPackedPerm_spec hperm).2
    (PackedPermPuncturedEquiv.punctureFinset v0 (decode 13 b)).map
      (PackedPermPuncturedEquiv.puncturedEquiv σ v0 hnew).toEmbedding =
        decode 12 (relabelMaskByPackedPerm w b) := by
  intro v0 σ hnew
  ext x
  constructor
  · intro hx
    rcases Finset.mem_map.mp hx with ⟨v,hv,hvx⟩
    have hvdec : v.val ∈ decode 13 b := by
      exact (Finset.mem_filter.mp hv).2
    have hbbit : b.testBit v.val.val = true := by
      have := Finset.mem_filter.mp hvdec
      exact this.2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hpos : packedPermPos w v.val.val = x.val := by
      have hvval := congrArg Fin.val hvx
      change ((PackedPermPuncturedEquiv.puncturedEquiv σ v0 hnew v).val : ℕ) = x.val at hvval
      rw [PackedPermPuncturedEquiv.puncturedEquiv_apply_val] at hvval
      have hpacked : (σ v.val).val = packedPermPos w v.val.val := by
        exact packedEquiv_val (by omega : 0 < 13) hperm v.val
      rw [hpacked] at hvval
      exact hvval
    have happly : (applyMaskPos 13 w b).testBit x.val = true := by
      rw [testBit_applyMaskPos]
      exact ⟨v.val.val, v.val.isLt, hbbit, hpos⟩
    change (relabelMaskByPackedPerm w b).testBit x.val = true
    exact happly
  · intro hx
    have ht : (relabelMaskByPackedPerm w b).testBit x.val = true :=
      (Finset.mem_filter.mp hx).2
    change (applyMaskPos 13 w b).testBit x.val = true at ht
    rw [testBit_applyMaskPos] at ht
    rcases ht with ⟨i,hi,hb,hpos⟩
    apply Finset.mem_map.mpr
    let v13 : Fin 13 := ⟨i,hi⟩
    have hvne : v13 ≠ v0 := by
      intro hv0eq
      have hp12 : packedPermPos w i = 12 := by
        have h1 : (σ v13).val = packedPermPos w i :=
          (packedEquiv_val (by omega : 0 < 13) hperm v13)
        rw [hv0eq, hnew] at h1
        have h12 : ((12 : Fin 13).val : ℕ) = 12 := rfl
        exact h1.symm.trans h12
      change packedPermPos w i = x.val at hpos
      have hx12 : x.val = 12 := by
        rw [← hpos, hp12]
      have hlt : x.val < 12 := x.isLt
      omega
    refine ⟨⟨v13,hvne⟩, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hb⟩
    · apply Fin.ext
      change ((PackedPermPuncturedEquiv.puncturedEquiv σ v0 hnew ⟨v13,hvne⟩).val : ℕ) = x.val
      rw [PackedPermPuncturedEquiv.puncturedEquiv_apply_val]
      have hpacked : (σ v13).val = packedPermPos w i :=
        (packedEquiv_val (by omega : 0 < 13) hperm v13)
      rw [hpacked]
      exact hpos


/-- Row-level large-block image identity in the exact form required by the Hindman residual
chain.  `targetBlocks` must be a mask representation of the target large-block family; the
packed row identity then turns the certificate block masks into the Fin12 decoded image. -/
theorem largeImage_eq_certDecode_of_packedRowIdentity
    (L : Finset (Finset (Fin 13)))
    (w : Nat) (targetBlocks certBlocks : List Nat)
    (hperm : packedPermOK 13 w = true)
    (hrow : rowPackedPermIdentityOK w targetBlocks certBlocks = true)
    (htarget : targetBlocks.toFinset.image (decode 13) =
      L.filter fun A => 3 ≤ A.card) :
    let v0 : Fin 13 := ⟨missingVertexOfPackedPerm w, (missingVertexOfPackedPerm_spec hperm).1⟩
    let σ : Fin 13 ≃ Fin 13 := packedEquiv (by omega : 0 < 13) hperm
    have hnew : σ v0 = 12 := by
      apply Fin.ext
      rw [packedEquiv_val (by omega : 0 < 13) hperm v0]
      exact (missingVertexOfPackedPerm_spec hperm).2
    (((L.filter fun A => 3 ≤ A.card).image (PackedPermPuncturedEquiv.punctureFinset v0)).image
      (Finset.map (PackedPermPuncturedEquiv.puncturedEquiv σ v0 hnew).toEmbedding)) =
      certBlocks.toFinset.image (decode 12) := by
  classical
  simp only [rowPackedPermIdentityOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨_hperm2, hsupport⟩, hrelabel⟩ := hrow
  intro v0 σ hnew
  calc
    (((L.filter fun A => 3 ≤ A.card).image (PackedPermPuncturedEquiv.punctureFinset v0)).image
      (Finset.map (PackedPermPuncturedEquiv.puncturedEquiv σ v0 hnew).toEmbedding))
        = (((targetBlocks.toFinset.image (decode 13)).image
            (PackedPermPuncturedEquiv.punctureFinset v0)).image
            (Finset.map (PackedPermPuncturedEquiv.puncturedEquiv σ v0 hnew).toEmbedding)) := by
          rw [htarget]
    _ = targetBlocks.toFinset.image (fun b =>
          decode 12 (relabelMaskByPackedPerm w b)) := by
          rw [Finset.image_image, Finset.image_image]
          apply Finset.image_congr
          intro b hb
          exact puncture_decode13_map_puncturedEquiv_eq_decode12_relabel hperm b
    _ = (targetBlocks.map (relabelMaskByPackedPerm w)).toFinset.image (decode 12) := by
          ext X
          simp
    _ = certBlocks.toFinset.image (decode 12) := by
          rw [hrelabel]


theorem testBit_unionMask_of_mem {blocks : List Nat} {b j : Nat}
    (hb : b ∈ blocks) (hj : b.testBit j = true) :
    (unionMask blocks).testBit j = true := by
  induction blocks with
  | nil => simp at hb
  | cons a as ih =>
      rw [unionMask, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
      rw [List.mem_cons] at hb
      rcases hb with rfl | hb
      · simp [hj]
      · have hih := ih hb
        exact Or.inr hih

theorem supportMaskExcept_testBit_self_false {m : Nat} (hm : m < 13) :
    (supportMaskExcept m).testBit m = false := by
  interval_cases m <;> decide

theorem not_mem_decode13_of_row_support
    (w : Nat) (targetBlocks : List Nat)
    (hperm : packedPermOK 13 w = true)
    (hsupport : unionMask targetBlocks =
      supportMaskExcept (missingVertexOfPackedPerm w))
    {b : Nat} (hb : b ∈ targetBlocks) :
    (⟨missingVertexOfPackedPerm w, (missingVertexOfPackedPerm_spec hperm).1⟩ : Fin 13) ∉
      decode 13 b := by
  intro hv
  have hbit : b.testBit (missingVertexOfPackedPerm w) = true := by
    exact (Finset.mem_filter.mp hv).2
  have hu := testBit_unionMask_of_mem hb hbit
  rw [hsupport] at hu
  have hmis := missingVertexOfPackedPerm_spec hperm
  have hfalse := supportMaskExcept_testBit_self_false hmis.1
  rw [hu] at hfalse
  contradiction

/-- The support part of packed row identity implies the missing vertex avoidance condition
required by the punctured Hindman geometry, once `targetBlocks` represents the large family. -/
theorem missing_vertex_avoid_large_of_packedRowIdentity
    (L : Finset (Finset (Fin 13)))
    (w : Nat) (targetBlocks certBlocks : List Nat)
    (hperm : packedPermOK 13 w = true)
    (hrow : rowPackedPermIdentityOK w targetBlocks certBlocks = true)
    (htarget : targetBlocks.toFinset.image (decode 13) =
      L.filter fun A => 3 ≤ A.card) :
    ∀ A ∈ L, 3 ≤ A.card →
      (⟨missingVertexOfPackedPerm w, (missingVertexOfPackedPerm_spec hperm).1⟩ : Fin 13) ∉ A := by
  classical
  simp only [rowPackedPermIdentityOK, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨_hperm2, hsupport⟩, _hrelabel⟩ := hrow
  intro A hAL hA3
  have hAfilt : A ∈ L.filter fun a => 3 ≤ a.card := Finset.mem_filter.mpr ⟨hAL,hA3⟩
  rw [← htarget] at hAfilt
  rcases Finset.mem_image.mp hAfilt with ⟨b,hb,hbeq⟩
  rw [← hbeq]
  exact not_mem_decode13_of_row_support w targetBlocks hperm hsupport (List.mem_toFinset.mp hb)


theorem blocks_bound_of_splitCertificateOK {blocks colors : List Nat}
    (h : splitCertificateOK 12 12 blocks colors = true) :
    blocks.all (· < 2 ^ 12) = true := by
  simp only [splitCertificateOK, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [List.all_eq_true]
  intro b hb
  have hlines : ∀ m ∈ completionLines 12 blocks, m < 2 ^ 12 := by
    simpa [List.all_eq_true, decide_eq_true_eq] using h.1.1.1.1.2
  exact decide_eq_true (hlines b (by rw [completionLines]; exact List.mem_append_left _ hb))

/-- Endpoint-shaped Hindman consequence of one packed-permutation row certificate.  The
remaining input `htarget` is the row-completeness fact that the target masks represent the
large blocks of `L`; everything else is extracted from the packed row certificate. -/
theorem exists_fin13SubtypeColoring_of_packedRowCertificate
    (L : Finset (Finset (Fin 13)))
    (w : Nat) (targetBlocks certBlocks : List Nat) (packedColors : Nat)
    (hrowcert : splitPackedPermRowCertificateOK w targetBlocks certBlocks packedColors = true)
    (htarget : targetBlocks.toFinset.image (decode 13) =
      L.filter fun A => 3 ≤ A.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Fin 13, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e) :
    ∃ d : L → Fin 13, ∀ A B : L, A ≠ B →
      (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  simp only [splitPackedPermRowCertificateOK, Bool.and_eq_true] at hrowcert
  obtain ⟨hrow, hcert⟩ := hrowcert
  have hperm : packedPermOK 13 w = true := by
    simp only [rowPackedPermIdentityOK, Bool.and_eq_true] at hrow
    exact hrow.1.1
  let v0 : Fin 13 := ⟨missingVertexOfPackedPerm w, (missingVertexOfPackedPerm_spec hperm).1⟩
  let σ : Fin 13 ≃ Fin 13 := packedEquiv (by omega : 0 < 13) hperm
  have hnew : σ v0 = 12 := by
    apply Fin.ext
    rw [packedEquiv_val (by omega : 0 < 13) hperm v0]
    exact (missingVertexOfPackedPerm_spec hperm).2
  have hlargeavoid : ∀ A ∈ L, 3 ≤ A.card → v0 ∉ A :=
    missing_vertex_avoid_large_of_packedRowIdentity L w targetBlocks certBlocks hperm hrow htarget
  have hlarge12 :
      (((L.filter fun A => 3 ≤ A.card).image (PackedPermPuncturedEquiv.punctureFinset v0)).image
        (Finset.map (PackedPermPuncturedEquiv.puncturedEquiv σ v0 hnew).toEmbedding)) =
        certBlocks.toFinset.image (decode 12) :=
    largeImage_eq_certDecode_of_packedRowIdentity L w targetBlocks certBlocks hperm hrow htarget
  exact PackedPermPuncturedEquiv.exists_fin13SubtypeColoring_of_certificate_of_largeImage
    L σ v0 hnew hsize hlin hcov hlargeavoid certBlocks
    (unpackFixed 4 ((completionLines 12 certBlocks).length) packedColors)
    (blocks_bound_of_splitCertificateOK hcert) hcert hlarge12

#print axioms exists_fin13SubtypeColoring_of_packedRowCertificate

end PackedPermSemantics
