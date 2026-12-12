import CliqueCoreRepresentatives
import E19m.PaddingClassificationForward
import E19m.IncidencePBDFull

/-!
Transport of natural-list design automorphisms into genuine `Fin 6` coordinate permutations.

This module is the bit-level bridge between the finite padding classifier and the geometric
incidence-type transport theorem.  It avoids kernel `decide` reflection for the transport itself:
the permutation action is proved once, coordinate by coordinate.
-/

namespace E19DesignAutomorphismTransport

open E19CliqueCoreRepresentatives

theorem bit_eq_testBit (m i : ℕ) :
    E19PaddingClassify.bit m i = 1 ↔ m.testBit i = true := by
  simp [E19PaddingClassify.bit, Nat.testBit]

theorem bit_le_one (m i : ℕ) : E19PaddingClassify.bit m i ≤ 1 := by
  unfold E19PaddingClassify.bit
  exact Nat.and_le_right

theorem testBit_bit_shift_eq (b k x : ℕ) (hb : b ≤ 1) :
    ((b <<< k).testBit x = true) ↔ x = k ∧ b = 1 := by
  interval_cases b <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow] <;> omega

theorem bit_testBit_zero_iff (m i : ℕ) :
    (E19PaddingClassify.bit m i).testBit 0 = true ↔ E19PaddingClassify.bit m i = 1 := by
  have hb := bit_le_one m i
  interval_cases E19PaddingClassify.bit m i <;> decide


theorem testBit_one_eq_true_iff (n : ℕ) :
    Nat.testBit 1 n = true ↔ n = 0 := by
  cases n with
  | zero => decide
  | succ n =>
      have hlt : (1 : ℕ) < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
      have hfalse : Nat.testBit 1 (n + 1) = false :=
        Nat.testBit_eq_false_of_lt hlt
      simp [hfalse]

theorem testBit_small_eq_true_iff (b n : ℕ) (hb : b ≤ 1) :
    b.testBit n = true ↔ n = 0 ∧ b = 1 := by
  interval_cases b
  · simp
  · simp [testBit_one_eq_true_iff n]

theorem shifted_small_bit_test_eq (b k x : ℕ) (hb : b ≤ 1) :
    (k ≤ x ∧ b.testBit (x - k) = true) ↔ x = k ∧ b = 1 := by
  rw [testBit_small_eq_true_iff b (x-k) hb]
  omega



theorem permuted_bit_disj_iff (x p0 p1 p2 p3 p4 p5 : ℕ)
    (B0 B1 B2 B3 B4 B5 : Prop) :
    (x = p0 ∧ B0) ∨ (x = p1 ∧ B1) ∨ (x = p2 ∧ B2) ∨
      (x = p3 ∧ B3) ∨ (x = p4 ∧ B4) ∨ (x = p5 ∧ B5) ↔
      (B0 ∧ p0 = x) ∨ (B1 ∧ p1 = x) ∨ (B2 ∧ p2 = x) ∨
        (B3 ∧ p3 = x) ∨ (B4 ∧ p4 = x) ∨ (B5 ∧ p5 = x) := by
  constructor
  · intro h
    rcases h with h|h|h|h|h|h
    · exact Or.inl ⟨h.2, h.1.symm⟩
    · exact Or.inr (Or.inl ⟨h.2, h.1.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1.symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, h.1.symm⟩))))
  · intro h
    rcases h with h|h|h|h|h|h
    · exact Or.inl ⟨h.2.symm, h.1⟩
    · exact Or.inr (Or.inl ⟨h.2.symm, h.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.symm, h.1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.symm, h.1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.symm, h.1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2.symm, h.1⟩))))

theorem finOfLt6_eq_iff_val (y : ℕ) (hy : y < 6) (j : Fin 6) :
    finOfLt6 y hy = j ↔ y = j.val := by
  constructor
  · intro h
    exact congrArg Fin.val h
  · intro h
    ext
    simp [finOfLt6, h]

theorem exists_fin6_iff (P : Fin 6 → Prop) :
    (∃ a : Fin 6, P a) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 ∨ P 5 := by
  constructor
  · rintro ⟨a,ha⟩
    fin_cases a <;> simp at ha <;> tauto
  · intro h
    rcases h with h0|h1|h2|h3|h4|h5
    · exact ⟨0,h0⟩
    · exact ⟨1,h1⟩
    · exact ⟨2,h2⟩
    · exact ⟨3,h3⟩
    · exact ⟨4,h4⟩
    · exact ⟨5,h5⟩

theorem maskToFinset_imageMask_eq_map
    (m : ℕ) (perm : List ℕ) (h : List.Perm perm canonical6) :
    E19PaddingClassify.maskToFinset (E19PaddingClassify.imageMask perm m) =
      (E19PaddingClassify.maskToFinset m).map
        (equivOfNatPerm perm h).toEmbedding := by
  have hlen : perm.length = 6 := by
    simpa [canonical6] using (List.Perm.length_eq h)
  ext x
  fin_cases x <;>
    (simp [hlen, E19PaddingClassify.maskToFinset, bit_eq_testBit,
      E19PaddingClassify.imageMask, Nat.testBit_lor, or_assoc,
      shifted_small_bit_test_eq, bit_le_one, equivOfNatPerm, exists_fin6_iff, finOfLt6_eq_iff_val] <;>
      exact permuted_bit_disj_iff _ _ _ _ _ _ _ _ _ _ _ _ _)
theorem img_equivOfNatPerm_eq_imageMask_toFinset
    (design perm : List ℕ) (h : List.Perm perm canonical6) :
    img (equivOfNatPerm perm h) ((design.map E19PaddingClassify.maskToFinset).toFinset) =
      ((design.map (E19PaddingClassify.imageMask perm)).map E19PaddingClassify.maskToFinset).toFinset := by
  ext q
  constructor
  · intro hq
    rw [img, Finset.mem_image] at hq
    obtain ⟨r,hr,hmap⟩ := hq
    rw [List.mem_toFinset, List.mem_map] at hr
    obtain ⟨m,hm,hrm⟩ := hr
    subst r
    have hmtransport := maskToFinset_imageMask_eq_map m perm h
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨E19PaddingClassify.imageMask perm m, ?_, ?_⟩
    · rw [List.mem_map]
      exact ⟨m, hm, rfl⟩
    · exact hmtransport.trans hmap
  · intro hq
    rw [List.mem_toFinset, List.mem_map] at hq
    obtain ⟨mi,hmi,hqmi⟩ := hq
    rw [List.mem_map] at hmi
    obtain ⟨m,hm,rfl⟩ := hmi
    have hmtransport := maskToFinset_imageMask_eq_map m perm h
    rw [img, Finset.mem_image]
    refine ⟨E19PaddingClassify.maskToFinset m, ?_, ?_⟩
    · rw [List.mem_toFinset, List.mem_map]
      exact ⟨m,hm,rfl⟩
    · rw [← hqmi]
      exact hmtransport.symm

theorem img_equivOfNatPerm_design_eq_self_of_auto
    (design perm : List ℕ) (h : List.Perm perm canonical6)
    (hauto : List.Perm (design.map (E19PaddingClassify.imageMask perm)) design) :
    img (equivOfNatPerm perm h) ((design.map E19PaddingClassify.maskToFinset).toFinset) =
      (design.map E19PaddingClassify.maskToFinset).toFinset := by
  rw [img_equivOfNatPerm_eq_imageMask_toFinset design perm h]
  have hp2 := List.Perm.map E19PaddingClassify.maskToFinset hauto
  ext q
  rw [List.mem_toFinset, List.mem_toFinset]
  exact List.Perm.mem_iff hp2


theorem idxOf_pmap_finOfLt6 (perm : List ℕ)
    (pf : ∀ x ∈ perm, x < 6) (x : Fin 6) :
    List.idxOf x (perm.pmap finOfLt6 pf) = posIn x.val perm := by
  induction perm with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.pmap_cons, posIn]
      by_cases hxy : x.val = y
      · subst y
        have hfin : finOfLt6 x.val (pf x.val (by simp)) = x := by
          ext
          rfl
        simp [List.idxOf_cons, hfin]
      · have hne : x ≠ y := by omega
        have hfin : ¬ finOfLt6 y (pf y (by simp)) = x := by
          intro h
          apply hne
          exact (congrArg Fin.val h).symm
        simp [List.idxOf_cons, hfin, hxy]
        have hrec := ih (fun z hz => pf z (List.mem_cons_of_mem y hz))
        omega

theorem equivOfNatPerm_symm_val_eq_posIn
    (perm : List ℕ) (h : List.Perm perm canonical6) (x : Fin 6) :
    ((equivOfNatPerm perm h).symm x).val = posIn x.val perm := by
  simp [equivOfNatPerm, finPermList]
  exact idxOf_pmap_finOfLt6 perm (memLt6_of_perm perm h) x

theorem posOfNat_eq_posIn (x : ℕ) (perm : List ℕ) :
    E19PaddingClassify.posOfNat x perm = posIn x perm := by
  induction perm with
  | nil => rfl
  | cons y ys ih =>
      simp [E19PaddingClassify.posOfNat, posIn, ih]
      split <;> omega



theorem privateVertices_reindex_child
    (A : Fin 6 → Finset (Fin 13)) (e : Fin 6 ≃ Fin 6) (i : Fin 6) :
    privateVertices (fun j => A (e.symm j)) i = privateVertices A (e.symm i) := by
  exact E19IncidencePBD.privateVertices_reindex A e i

theorem getD_privateCountList_val_eq
    (A : Fin 6 → Finset (Fin 13)) (i : Fin 6) :
    (privateCountList A).getD i.val 0 = (privateVertices A i).card := by
  fin_cases i <;> rfl


theorem privateCountList_getD_posIn_eq
    (A : Fin 6 → Finset (Fin 13)) (perm : List ℕ) (h : List.Perm perm canonical6) (x : Fin 6) :
    (privateCountList A).getD (posIn x.val perm) 0 =
      (privateVertices (fun j => A ((equivOfNatPerm perm h).symm j)) x).card := by
  rw [← equivOfNatPerm_symm_val_eq_posIn perm h x]
  rw [privateVertices_reindex_child A (equivOfNatPerm perm h) x]
  exact getD_privateCountList_val_eq A ((equivOfNatPerm perm h).symm x)

theorem actPad_privateCountList_eq_reindex
    (A : Fin 6 → Finset (Fin 13)) (perm : List ℕ) (h : List.Perm perm canonical6) :
    E19PaddingClassify.actPad (privateCountList A) perm =
      privateCountList (fun j => A ((equivOfNatPerm perm h).symm j)) := by
  simp [E19PaddingClassify.actPad, privateCountList, posOfNat_eq_posIn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact privateCountList_getD_posIn_eq A perm h 0
  · exact privateCountList_getD_posIn_eq A perm h 1
  · exact privateCountList_getD_posIn_eq A perm h 2
  · exact privateCountList_getD_posIn_eq A perm h 3
  · exact privateCountList_getD_posIn_eq A perm h 4
  · exact privateCountList_getD_posIn_eq A perm h 5


theorem incTypes_reindex_child
    (A : Fin 6 → Finset (Fin 13)) (e : Fin 6 ≃ Fin 6) :
    incTypes (fun i => A (e.symm i)) = img e (incTypes A) := by
  exact E19IncidencePBD.incTypes_reindex A e

theorem img_equivOfNatPerm_designFinset_eq_self_of_auto
    (ty : ℕ) (perm : List ℕ) (h : List.Perm perm canonical6)
    (hauto : List.Perm ((E19PaddingClassify.designOf ty).map
      (E19PaddingClassify.imageMask perm)) (E19PaddingClassify.designOf ty)) :
    img (equivOfNatPerm perm h) (E19PaddingClassify.designFinset ty) =
      E19PaddingClassify.designFinset ty := by
  exact img_equivOfNatPerm_design_eq_self_of_auto
    (E19PaddingClassify.designOf ty) perm h hauto

theorem incTypes_reindexed_eq_designFinset_of_auto
    (A : Fin 6 → Finset (Fin 13)) (ty : ℕ) (perm : List ℕ)
    (h : List.Perm perm canonical6)
    (hauto : List.Perm ((E19PaddingClassify.designOf ty).map
      (E19PaddingClassify.imageMask perm)) (E19PaddingClassify.designOf ty))
    (hinc : incTypes A = E19PaddingClassify.designFinset ty) :
    incTypes (fun j => A ((equivOfNatPerm perm h).symm j)) =
      E19PaddingClassify.designFinset ty := by
  rw [incTypes_reindex_child, hinc]
  exact img_equivOfNatPerm_designFinset_eq_self_of_auto ty perm h hauto

end E19DesignAutomorphismTransport
