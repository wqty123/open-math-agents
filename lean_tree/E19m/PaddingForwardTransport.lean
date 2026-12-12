import E19m.PaddingClassificationForward
import E19m.PBD6TransportRelabel

/-!
Conversion of the forward padding-classification witness permutation into a genuine
`Fin 6` equivalence, and of the corrected forward `actPad` list action into the
function-level inverse-pullback form used by vertex transport.

Here `p` is the forward label action: old block label `i` moves to new coordinate `p[i]`.
Consequently the induced vector of values is pulled back by the inverse coordinate map:
`newPad[j] = oldPad[p⁻¹ j]`.  This is exactly the forward incidence action convention.
-/

namespace E19PaddingForwardTransport

open E19PaddingClassify E19PBD6TransportRelabel

def vecOfList (l : List ℕ) : Fin 6 → ℕ := fun j => l.getD j.val 0

theorem exists_equiv_of_perm_list (p : List ℕ)
    (hp : List.Perm p [0,1,2,3,4,5]) :
    ∃ e : Fin 6 ≃ Fin 6, ∀ i : Fin 6, (e i).val = p.getD i.val 0 := by
  classical
  have hlen : p.length = 6 := by
    have := hp.length_eq
    simpa using this
  have hnodup : p.Nodup := by
    have hiff := List.Perm.nodup_iff hp
    exact hiff.mpr (by decide)
  have hbound : ∀ i : Fin 6, p.getD i.val 0 < 6 := by
    intro i
    have hi : i.val < p.length := by rw [hlen]; exact i.isLt
    rw [List.getD_eq_getElem p 0 hi]
    have hmem : p[i.val] ∈ p := List.getElem_mem hi
    have hmem0 := hp.mem_iff.mp hmem
    simp at hmem0
    omega
  let f : Fin 6 → Fin 6 := fun i => ⟨p.getD i.val 0, hbound i⟩
  have hinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    have hv : (f a).val = (f b).val := congrArg Fin.val hab
    have haq : p.getD a.val 0 = p[a.val] := by
      exact List.getD_eq_getElem p 0 (by rw [hlen]; exact a.isLt)
    have hbq : p.getD b.val 0 = p[b.val] := by
      exact List.getD_eq_getElem p 0 (by rw [hlen]; exact b.isLt)
    have hlist : p[a.val] = p[b.val] := by
      rw [← haq, ← hbq]
      exact hv
    have hiff := hnodup.getElem_inj_iff (i := a.val) (hi := by rw [hlen]; exact a.isLt)
      (j := b.val) (hj := by rw [hlen]; exact b.isLt)
    exact hiff.mp hlist
  have hsurj : Function.Surjective f := (Finite.injective_iff_surjective).mp hinj
  let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨e, ?_⟩
  intro i
  rfl

theorem posOfNat_lt_length {x : ℕ} :
    ∀ {xs : List ℕ}, x ∈ xs → posOfNat x xs < xs.length
  | y :: ys, hx => by
    simp only [posOfNat]
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy]
      have hxys : x ∈ ys := by
        simpa [hxy] using hx
      exact posOfNat_lt_length hxys

theorem getElem_posOfNat {x : ℕ} :
    ∀ {xs : List ℕ} (hx : x ∈ xs),
      xs[(posOfNat x xs)]' (posOfNat_lt_length hx) = x
  | y :: ys, hx => by
    simp only [posOfNat]
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy]
      have hxys : x ∈ ys := by
        simpa [hxy] using hx
      exact getElem_posOfNat hxys

theorem getD_posOfNat {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) :
    xs.getD (posOfNat x xs) 0 = x := by
  rw [List.getD_eq_getElem xs 0 (posOfNat_lt_length hx)]
  exact getElem_posOfNat hx

theorem equiv_symm_val_eq_posOfNat (p : List ℕ)
    (hp : List.Perm p [0,1,2,3,4,5])
    (e : Fin 6 ≃ Fin 6)
    (he : ∀ i : Fin 6, (e i).val = p.getD i.val 0)
    (j : Fin 6) :
    (e.symm j).val = posOfNat j.val p := by
  have hlen : p.length = 6 := by
    have := hp.length_eq
    simpa using this
  have hnodup : p.Nodup := by
    have hiff := List.Perm.nodup_iff hp
    exact hiff.mpr (by decide)
  let a : Fin 6 := e.symm j
  have haval : p.getD a.val 0 = j.val := by
    rw [← he a]
    change (e (e.symm j)).val = j.val
    simp
  have hjmem : j.val ∈ p := by
    apply hp.mem_iff.mpr
    fin_cases j <;> simp
  have hposval : p.getD (posOfNat j.val p) 0 = j.val := getD_posOfNat hjmem
  have haLT : a.val < p.length := by rw [hlen]; exact a.isLt
  have hpLT : posOfNat j.val p < p.length := posOfNat_lt_length hjmem
  have hgeta : p[a.val] = j.val := by
    rw [← List.getD_eq_getElem p 0 haLT]
    exact haval
  have hgetpos : p[posOfNat j.val p] = j.val := by
    rw [← List.getD_eq_getElem p 0 hpLT]
    exact hposval
  have hiff := hnodup.getElem_inj_iff (i := a.val) (hi := haLT)
    (j := posOfNat j.val p) (hj := hpLT)
  exact hiff.mp (hgeta.trans hgetpos.symm)

theorem vecOfList_actPad (pad p : List ℕ) :
    vecOfList (actPad pad p) = fun j => pad.getD (posOfNat j.val p) 0 := by
  funext j
  fin_cases j <;> rfl

/-- Corrected forward `actPad` is inverse-pullback at the level of functions. -/
theorem actPad_vec_eq_padPullback (pad p : List ℕ)
    (hp : List.Perm p [0,1,2,3,4,5])
    (e : Fin 6 ≃ Fin 6)
    (he : ∀ i : Fin 6, (e i).val = p.getD i.val 0) :
    vecOfList (actPad pad p) = padPullback (vecOfList pad) e.symm := by
  funext j
  calc
    vecOfList (actPad pad p) j = pad.getD (posOfNat j.val p) 0 := by
      exact congrFun (vecOfList_actPad pad p) j
    _ = pad.getD (e.symm j).val 0 := by
      rw [← equiv_symm_val_eq_posOfNat p hp e he j]
    _ = padPullback (vecOfList pad) e.symm j := rfl

theorem bit_eq_one_iff_testBit (m i : ℕ) :
    bit m i = 1 ↔ m.testBit i = true := by
  unfold bit Nat.testBit
  rw [Nat.and_comm ((m >>> i)) 1]
  simp only [bne_iff_ne]
  constructor
  · intro h
    rw [h]
    norm_num
  · intro h
    have hle : (1 &&& (m >>> i)) ≤ 1 := Nat.and_le_left
    omega

theorem bit_le_one (m i : ℕ) : bit m i ≤ 1 := by
  unfold bit
  exact Nat.and_le_right

theorem testBit_shifted_bit (b s j : ℕ) (hb : b ≤ 1) :
    ((b <<< s).testBit j = true) ↔ b = 1 ∧ s = j := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with rfl | rfl
  · simp
  · rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp

theorem testBit_imageMask (p : List ℕ) (m j : ℕ) :
    (imageMask p m).testBit j = true ↔
      ∃ k : Fin 6, bit m k.val = 1 ∧ p.getD k.val 0 = j := by
  unfold imageMask
  repeat rw [Nat.testBit_or]
  simp only [Bool.or_eq_true]
  repeat rw [testBit_shifted_bit _ _ _ (bit_le_one _ _)]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  · rintro ⟨k, hk⟩
    fin_cases k <;> simp only at hk ⊢ <;> tauto

/-- Pointwise semantic meaning of forward `imageMask`: old bit `i` moves to `e i`. -/
theorem maskToFinset_imageMask_eq_map (p : List ℕ)
    (e : Fin 6 ≃ Fin 6)
    (he : ∀ i : Fin 6, (e i).val = p.getD i.val 0)
    (m : ℕ) :
    maskToFinset (imageMask p m) = (maskToFinset m).map e.toEmbedding := by
  ext j
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hbit
    have ht : (imageMask p m).testBit j.val = true := (bit_eq_one_iff_testBit _ _).mp hbit
    obtain ⟨k, hkbit, hpk⟩ := (testBit_imageMask p m j.val).mp ht
    refine ⟨k, ?_, ?_⟩
    · exact hkbit
    · apply Fin.ext
      rw [he k, hpk]
  · rintro ⟨k, hkbit, rfl⟩
    have ht : (imageMask p m).testBit (e k).val = true := by
      apply (testBit_imageMask p m (e k).val).mpr
      exact ⟨k, hkbit, (he k).symm⟩
    exact (bit_eq_one_iff_testBit _ _).mpr ht

theorem map_imageMask_maskToFinset (p : List ℕ)
    (e : Fin 6 ≃ Fin 6)
    (he : ∀ i : Fin 6, (e i).val = p.getD i.val 0) :
    ∀ design : List ℕ,
      ((design.map (imageMask p)).map maskToFinset) =
        (design.map maskToFinset).map fun q => q.map e.toEmbedding
  | [] => by simp
  | x :: xs => by
      simp [map_imageMask_maskToFinset p e he xs,
        maskToFinset_imageMask_eq_map p e he x]

theorem list_map_toFinset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (xs : List α) :
    (xs.map f).toFinset = xs.toFinset.image f := by
  exact (Finset.image_toFinset (f := f) (s := (xs : Multiset α))).symm

theorem listperm_tofinset {α : Type*} [DecidableEq α] {xs ys : List α} (h : List.Perm xs ys) :
    xs.toFinset = ys.toFinset := by
  ext x
  simp [h.mem_iff]

/-- Family-level meaning of the automorphism permutation: the forward coordinate
permutation maps the PBD type set exactly to itself. -/
theorem image_designFinset_eq_self_of_isAuto (ty : ℕ) (p : List ℕ)
    (e : Fin 6 ≃ Fin 6)
    (he : ∀ i : Fin 6, (e i).val = p.getD i.val 0)
    (hauto : List.Perm ((designOf ty).map (imageMask p)) (designOf ty)) :
    (designFinset ty).image (Finset.map e.toEmbedding) = designFinset ty := by
  classical
  have hpermq := hauto.map maskToFinset
  have hsets := listperm_tofinset hpermq
  rw [map_imageMask_maskToFinset p e he, list_map_toFinset] at hsets
  exact hsets

#print axioms maskToFinset_imageMask_eq_map
#print axioms image_designFinset_eq_self_of_isAuto

/-- Packaged transport-facing form of finite padding classification.  The witness list
permutation becomes a genuine forward equivalence; the corrected `actPad` becomes the
inverse-pullback equality needed by point transport, while incidence masks use the same
forward action. -/
theorem exists_padding_witness_transport_data
    (ty : ℕ) (pad : List ℕ)
    (hty : ty < 10)
    (hlen : pad.length = 6)
    (hbounds : ∀ z ∈ ((List.range 6).map (deg (designOf ty))).zip pad,
      (3 - z.1) ≤ z.2 ∧ z.1 + z.2 ≤ 5)
    (hviable : viable (designOf ty) ((List.range 6).map (deg (designOf ty))) pad = true) :
    ∃ e : Fin 6 ≃ Fin 6, ∃ rep : List ℕ,
      (designFinset ty).image (Finset.map e.toEmbedding) = designFinset ty ∧
      padPullback (vecOfList pad) e.symm = vecOfList rep ∧
      rep ∈ repsOf ty := by
  obtain ⟨perm, rep, hp, hauto, hact, hrep⟩ :=
    exists_padding_witness_semantic ty pad hty hlen hbounds hviable
  obtain ⟨e, he⟩ := exists_equiv_of_perm_list perm hp
  refine ⟨e, rep, ?_, ?_, hrep⟩
  · exact image_designFinset_eq_self_of_isAuto ty perm e he hauto
  · rw [← hact]
    exact (actPad_vec_eq_padPullback pad perm hp e he).symm

#print axioms exists_padding_witness_transport_data

#print axioms exists_equiv_of_perm_list
#print axioms actPad_vec_eq_padPullback

end E19PaddingForwardTransport
