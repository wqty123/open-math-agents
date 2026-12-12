import E19m.Bridge
import E19m.TerminalCompute

/-!
Concrete saturation checker ⇒ `legalStepProp`-shaped abstract step.

* Node keys `t : List ℕ` (candidate indices); `stateOf t` is the decoded finset of
  `core ++ t.map cand`.  No parse correctness: `mem` is ANY membership function and the
  catalog is *defined* as `{t // mem t}`; the only requirement is that every member node
  was checked (`hmem`).
* Witnesses `(w, t')` are untrusted (decoded from any bitstream); each is rechecked by
  `permOK` + set equality of the relabeled block list with `t'`'s block list.
* No core-automorphism check is needed: set equality already includes the core.
-/

open Finset E19Atomic E19AtomicMask

namespace E19Sat

theorem shift_and_one (b i : ℕ) : ((b >>> i) &&& 1) = if b.testBit i then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ i) with h | h <;> simp [h]

theorem popc_eq_sum (b : ℕ) : popc b = ∑ i ∈ Finset.range 13, if b.testBit i then 1 else 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← shift_and_one, popc,
    Nat.shiftRight_zero, zero_add]

theorem card_decode (b : ℕ) : (decode 13 b).card = popc b := by
  have h : (decode 13 b).map Fin.valEmbedding = (Finset.range 13).filter (fun i => b.testBit i) := by
    ext i
    simp only [decode, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j.isLt, hj⟩
    · rintro ⟨hi, hb⟩; exact ⟨⟨i, hi⟩, hb, rfl⟩
  rw [← card_map, h, popc_eq_sum, Finset.card_eq_sum_ones, Finset.sum_filter]

def stateOf (core candL t : List ℕ) : Finset (Finset (Fin 13)) :=
  (blocksOf core candL t).toFinset.image (decode 13)

theorem satOK_append (core candL : List ℕ) (candC : List (ℕ × ℕ)) (perms : List ℕ)
    (mem : List ℕ → Bool) (a b : List (List ℕ × List (ℕ × List ℕ))) :
    satOK core candL candC perms mem (a ++ b) =
      (satOK core candL candC perms mem a && satOK core candL candC perms mem b) := by
  simp [satOK, List.all_append]

/-! ### Semantic legality -/

def costF (W : Finset (Finset (Fin 13))) : ℕ := ∑ U ∈ W, costof U.card

def Legal (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : Prop :=
  3 ≤ B.card ∧ B.card ≤ 5 ∧ (∀ U ∈ W, (B ∩ U).card ≤ 1) ∧ costF W + costof B.card ≤ 23

abbrev img (e : Fin 13 ≃ Fin 13) (W : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  W.image (Finset.map e.toEmbedding)

theorem costF_img (e : Fin 13 ≃ Fin 13) (W : Finset (Finset (Fin 13))) :
    costF (img e W) = costF W := by
  unfold costF img
  rw [sum_image (fun x _ y _ h => map_injective _ h)]
  simp [card_map]

theorem legal_img {e : Fin 13 ≃ Fin 13} {W : Finset (Finset (Fin 13))} {B : Finset (Fin 13)}
    (h : Legal W B) : Legal (img e W) (B.map e.toEmbedding) := by
  obtain ⟨h3, h5, hlin, hc⟩ := h
  refine ⟨by rw [card_map]; exact h3, by rw [card_map]; exact h5, ?_, ?_⟩
  · intro U hU
    obtain ⟨U0, hU0, rfl⟩ := mem_image.mp hU
    rw [← map_inter, card_map]; exact hlin U0 hU0
  · rw [costF_img, card_map]; exact hc

/-! ### Bit-level bridge -/

theorem dec_inj {bs : List ℕ} (hb : ∀ u ∈ bs, u < 8192) :
    Set.InjOn (decode 13) (bs.toFinset : Set ℕ) := by
  intro x hx y hy h
  have hx' : x < 2 ^ 13 := hb x (List.mem_toFinset.mp hx)
  have hy' : y < 2 ^ 13 := hb y (List.mem_toFinset.mp hy)
  rw [← encode_decode hx', ← encode_decode hy', h]

theorem costL_eq {bs : List ℕ} (hw : wfBlocks bs = true) :
    costL bs = costF (bs.toFinset.image (decode 13)) := by
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hb, hnd⟩ := hw
  unfold costF costL
  rw [sum_image (dec_inj hb)]
  simp only [card_decode]
  rw [List.sum_toFinset _ hnd]

theorem legalBits_of_legal {bs : List ℕ} (hw : wfBlocks bs = true) {B : Finset (Fin 13)}
    (h : Legal (bs.toFinset.image (decode 13)) B) : legalBits bs (encode B) = true := by
  obtain ⟨h3, h5, hlin, hc⟩ := h
  have hb : ∀ u ∈ bs, u < 8192 := by
    have := hw; simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact this.1
  have hp : popc (encode B) = B.card := by rw [← card_decode, decode_encode]
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, hp]
  refine ⟨⟨⟨⟨encode_lt B, h3⟩, h5⟩, ?_⟩, ?_⟩
  · intro u hu
    have hu' : u < 2 ^ 13 := hb u hu
    have hmem : decode 13 u ∈ bs.toFinset.image (decode 13) :=
      mem_image_of_mem _ (List.mem_toFinset.mpr hu)
    have hcap := hlin _ hmem
    have : clear (encode B &&& u) == 0 := by
      rw [clear_zero_test, ← encode_decode hu', ← encode_inter, count_encode, decide_eq_true_eq]
      exact hcap
    exact beq_iff_eq.mp this
  · rw [costL_eq hw]; exact hc

theorem costL_append (xs ys : List ℕ) : costL (xs ++ ys) = costL xs + costL ys := by
  simp [costL, List.map_append, List.sum_append]

theorem legalBits_core {core xs : List ℕ} {b : ℕ} (h : legalBits (core ++ xs) b = true) :
    legalBits core b = true := by
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_append, costL_append] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, _⟩⟩, h5⟩ := h
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, by omega⟩

theorem mem_candList {core : List ℕ} {b : ℕ} (h : legalBits core b = true) :
    b ∈ candList core := by
  have hb : b < 8192 := by
    simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hb, h⟩

theorem checkNode_sound {core candL perms : List ℕ} {mem : List ℕ → Bool} {bs ext : List ℕ}
    {cst : ℕ} : ∀ (cs : List (ℕ × ℕ)) (ws : List (ℕ × List ℕ)),
      checkNode core candL perms mem bs ext cst cs ws = true →
      ∀ bc ∈ cs, quickLegal ext cst bc = true →
        ∃ w, attemptOK core candL perms mem bs bc.1 w = true := by
  intro cs
  induction cs with
  | nil => intro _ _ b hb; simp at hb
  | cons c cs ih =>
    intro ws h b hb hl
    unfold checkNode at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [if_pos hl] at h
      cases ws with
      | nil => exact absurd h (by simp)
      | cons w ws' =>
        simp only [Bool.and_eq_true] at h
        exact ⟨w, h.1⟩
    · by_cases hc : quickLegal ext cst c = true
      · rw [if_pos hc] at h
        cases ws with
        | nil => exact absurd h (by simp)
        | cons w ws' =>
          simp only [Bool.and_eq_true] at h
          exact ih ws' h.2 b hb' hl
      · rw [if_neg hc] at h
        exact ih ws h b hb' hl

theorem quickLegal_of_legalBits {core ext : List ℕ} {b : ℕ}
    (h : legalBits (core ++ ext) b = true) :
    quickLegal ext (costL (core ++ ext)) (b, costof (popc b)) = true := by
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_append] at h
  simp only [quickLegal, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h.1.2.2, h.2⟩

theorem setEqL_toFinset {xs ys : List ℕ} (h : setEqL xs ys = true) : xs.toFinset = ys.toFinset := by
  simp only [setEqL, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  ext x; simp only [List.mem_toFinset]
  exact ⟨h.1 x, h.2 x⟩

theorem testBit_setBits : ∀ (xs : List ℕ) (x : ℕ), (setBits xs).testBit x = decide (x ∈ xs)
  | [], x => by simp [setBits]
  | b :: bs, x => by
    rw [setBits, Nat.testBit_or, testBit_setBits bs x, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : x = b
    · simp [h]
    · have h' : b ≠ x := fun e => h e.symm
      simp [h, h']

theorem setEqB_toFinset {xs ys : List ℕ} (h : setEqB xs ys = true) : xs.toFinset = ys.toFinset := by
  simp only [setEqB, Bool.and_eq_true, List.all_eq_true] at h
  ext x
  simp only [List.mem_toFinset]
  constructor
  · intro hx
    exact List.contains_iff_mem.mp (h.1 x hx)
  · intro hx
    exact List.contains_iff_mem.mp (h.2 x hx)

/-! ### Main: checker ⇒ abstract saturation step -/

theorem sat_step {core candL : List ℕ} {candC : List (ℕ × ℕ)} {perms : List ℕ}
    {mem : List ℕ → Bool} {nodes : List (List ℕ × List (ℕ × List ℕ))}
    (hsat : satOK core candL candC perms mem nodes = true) (hc : candL = candList core)
    (hcc : candC = candCost candL) (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ ws, (t, ws) ∈ nodes)
    (t : List ℕ) (ht : mem t = true) (e : Fin 13 ≃ Fin 13)
    (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13))
    (hW : stateOf core candL t = img e W) (hL : Legal W B) :
    ∃ t', mem t' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      stateOf core candL t' = img e' (insert B W) := by
  classical
  obtain ⟨ws, hws⟩ := hmem t ht
  have hnode := List.all_eq_true.mp hsat _ hws
  simp only [Bool.and_eq_true] at hnode
  obtain ⟨hwf, hchk⟩ := hnode
  set bs := blocksOf core candL t with hbs
  have hL1 : Legal (bs.toFinset.image (decode 13)) (B.map e.toEmbedding) := by
    have := legal_img (e := e) hL
    rw [← hW] at this; exact this
  have hlb := legalBits_of_legal hwf hL1
  have hin : encode (B.map e.toEmbedding) ∈ candL := by
    rw [hc]; exact mem_candList (legalBits_core hlb)
  have hinC : (encode (B.map e.toEmbedding), costof (popc (encode (B.map e.toEmbedding)))) ∈ candC := by
    rw [hcc]; exact List.mem_map.mpr ⟨_, hin, rfl⟩
  obtain ⟨⟨pid, t'⟩, hatt⟩ := checkNode_sound candC ws hchk _ hinC (quickLegal_of_legalBits hlb)
  simp only [attemptOK, Bool.and_eq_true, decide_eq_true_eq] at hatt
  obtain ⟨⟨hpid, hm'⟩, hse⟩ := hatt
  have hp : permOK 13 (perms.getD pid 0) = true := by
    rw [List.getD_eq_getElem _ _ hpid]
    exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
  set g := posEquiv (by decide : 0 < 13) hp with hg
  refine ⟨t', hm', e.trans g, ?_⟩
  have h1 : stateOf core candL t' =
      (((encode (B.map e.toEmbedding)) :: bs).toFinset.image (decode 13)).image
        (Finset.map g.toEmbedding) := by
    unfold stateOf
    rw [← setEqB_toFinset hse, image_relabel]
  rw [h1, List.toFinset_cons, image_insert, decode_encode]
  have h2 : bs.toFinset.image (decode 13) = img e W := hW
  rw [h2]
  ext X
  simp only [img, mem_image, mem_insert]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rcases hY with rfl | ⟨Z, hZ, rfl⟩
    · exact ⟨B, Or.inl rfl, by rw [Finset.map_map]; rfl⟩
    · exact ⟨Z, Or.inr hZ, by rw [Finset.map_map]; rfl⟩
  · rintro ⟨Z, hZ, rfl⟩
    rcases hZ with rfl | hZ
    · exact ⟨Z.map e.toEmbedding, Or.inl rfl, by rw [Finset.map_map]; rfl⟩
    · exact ⟨Z.map e.toEmbedding, Or.inr ⟨Z, hZ, rfl⟩, by rw [Finset.map_map]; rfl⟩

end E19Sat
