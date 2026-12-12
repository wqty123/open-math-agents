import E19m.TargetViability

/-!
Exact-support-target variant of the semantic saturation checker.

Candidates which cannot occur in an exact-support completion are skipped without witnesses.
The skipped condition is precisely the compact certificate viability rule; the arithmetic
justification is in `TargetViability.lean`.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E E19TargetViability

namespace E19SatTarget

theorem checkNodeTarget_sound {target : ℕ} {core candL perms : List ℕ} {mem : List ℕ → Bool}
    {bs ext : List ℕ} {cst : ℕ} : ∀ (cs : List (ℕ × ℕ)) (ws : List (ℕ × List ℕ)),
      checkNodeTarget target core candL perms mem bs ext cst cs ws = true →
      ∀ bc ∈ cs, quickLegal ext cst bc = true → quickViable target bs cst bc = true →
        ∃ w, attemptOK core candL perms mem bs bc.1 w = true := by
  intro cs
  induction cs with
  | nil => intro _ _ b hb; simp at hb
  | cons c cs ih =>
    intro ws h b hb hl hv
    unfold checkNodeTarget at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [if_pos hl, if_pos hv] at h
      cases ws with
      | nil => exact absurd h (by simp)
      | cons w ws' =>
        simp only [Bool.and_eq_true] at h
        exact ⟨w, h.1⟩
    · by_cases hc1 : quickLegal ext cst c = true
      · rw [if_pos hc1] at h
        by_cases hc2 : quickViable target bs cst c = true
        · rw [if_pos hc2] at h
          cases ws with
          | nil => exact absurd h (by simp)
          | cons w ws' =>
            simp only [Bool.and_eq_true] at h
            exact ih ws' h.2 b hb' hl hv
        · rw [if_neg hc2] at h
          exact ih ws h b hb' hl hv
      · rw [if_neg hc1] at h
        exact ih ws h b hb' hl hv

theorem decode_or (x y : ℕ) : decode 13 (x ||| y) = decode 13 x ∪ decode 13 y := by
  ext i
  simp [decode, Nat.testBit_or]

theorem supBits_cons (b : ℕ) (bs : List ℕ) : supBits (b :: bs) = b ||| supBits bs := by
  simp [supBits]

theorem insert_img_sat (e : Fin 13 ≃ Fin 13) (B : Finset (Fin 13)) (W : Fam) :
    insert (B.map e.toEmbedding) (img e W) = img e (insert B W) := by
  ext X
  simp only [img, mem_insert, mem_image]
  constructor
  · rintro (rfl | ⟨Z, hZ, rfl⟩)
    · exact ⟨B, Or.inl rfl, rfl⟩
    · exact ⟨Z, Or.inr hZ, rfl⟩
  · rintro ⟨Z, hZ, rfl⟩
    rcases hZ with rfl | hZ
    · exact Or.inl rfl
    · exact Or.inr ⟨Z, hZ, rfl⟩

theorem map_mem_img_iff (e : Fin 13 ≃ Fin 13) (B : Finset (Fin 13)) (W : Fam) :
    B.map e.toEmbedding ∈ img e W ↔ B ∈ W := by
  simp only [img, mem_image]
  constructor
  · rintro ⟨X, hX, hmap⟩
    have : X = B := Finset.map_injective e.toEmbedding hmap
    simpa [this] using hX
  · intro h
    exact ⟨B, h, rfl⟩


theorem quickViable_of_completion {target : ℕ} {core candL : List ℕ} {t : List ℕ}
    {bs : List ℕ} {H W : Fam} {B : Finset (Fin 13)} {e : Fin 13 ≃ Fin 13}
    (hbs : bs = blocksOf core candL t) (hwf : wfBlocks bs = true)
    (hW : stateOf core candL t = img e W) (hBW : B ∉ W)
    (hv : completionViable H W B) (htarget : target = (H.biUnion id).card)
    {bc : ℕ × ℕ} (hb1 : bc.1 = encode (B.map e.toEmbedding))
    (hb2 : bc.2 = costof (popc bc.1)) :
    quickViable target bs (costL bs) bc = true := by
  classical
  let A : Finset (Fin 13) := B.map e.toEmbedding
  let S : Fam := bs.toFinset.image (decode 13)
  have hS : S = stateOf core candL t := by
    simp [S, stateOf, hbs]
  have hSW : S = img e W := by rwa [hS]
  have hAnot : A ∉ S := by
    intro hA
    have hAimg : A ∈ img e W := by rwa [hSW] at hA
    exact hBW ((map_mem_img_iff e B W).mp hAimg)
  have hins : insert A S = img e (insert B W) := by
    rw [hSW]
    exact insert_img_sat e B W
  have hpopb : popc bc.1 = A.card := by
    rw [hb1, ← card_decode, decode_encode]
  have hcostbs : costL bs = costF S := costL_eq hwf
  have hcostins1 : costF (insert A S) = costF S + costof A.card := by
    unfold costF
    rw [Finset.sum_insert hAnot, Nat.add_comm]
  have hcostins2 : costF (insert A S) = costF (insert B W) := by
    rw [hins, costF_img]
  have hcc : costL bs + bc.2 = costF (insert B W) := by
    rw [hb2, hpopb, hcostbs, ← hcostins1, hcostins2]
  have hsuppop1 : popc (supBits bs ||| bc.1) = ((insert A S).biUnion id).card := by
    rw [← card_decode, decode_or, hb1, decode_encode, decode_supBits]
    rw [Finset.biUnion_insert, id, Finset.union_comm]
  have hsuppop : popc (supBits bs ||| bc.1) = ((insert B W).biUnion id).card := by
    rw [hsuppop1, hins, card_supp_img]
  simp only [quickViable, Bool.and_eq_true, decide_eq_true_eq]
  rw [hsuppop, hcc, htarget]
  exact ⟨hv.1, hv.2⟩


/-- Exact-target saturation checker ⇒ abstract saturation step for viable extensions. -/
theorem sat_step_target {target : ℕ} {core candL : List ℕ} {candC : List (ℕ × ℕ)} {perms : List ℕ}
    {mem : List ℕ → Bool} {nodes : List (List ℕ × List (ℕ × List ℕ))}
    (hsat : satOKTarget target core candL candC perms mem nodes = true) (hc : candL = candList core)
    (hcc : candC = candCost candL) (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ ws, (t, ws) ∈ nodes)
    (t : List ℕ) (ht : mem t = true) (e : Fin 13 ≃ Fin 13)
    {H W : Fam} {B : Finset (Fin 13)}
    (hW : stateOf core candL t = img e W) (hL : Legal W B) (hBW : B ∉ W)
    (hv : completionViable H W B) (htarget : target = (H.biUnion id).card) :
    ∃ t', mem t' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      stateOf core candL t' = img e' (insert B W) := by
  classical
  obtain ⟨ws, hws⟩ := hmem t ht
  have hnode := List.all_eq_true.mp hsat _ hws
  simp only [satOKTarget, Bool.and_eq_true] at hnode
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
  have hquick := quickLegal_of_legalBits hlb
  have hvbit : quickViable target bs (costL bs)
      (encode (B.map e.toEmbedding), costof (popc (encode (B.map e.toEmbedding)))) = true := by
    exact quickViable_of_completion rfl hwf hW hBW hv htarget rfl rfl
  obtain ⟨⟨pid, t'⟩, hatt⟩ := checkNodeTarget_sound candC ws hchk _ hinC hquick hvbit
  simp only [attemptOK, Bool.and_eq_true, decide_eq_true_eq] at hatt
  obtain ⟨⟨hpid, hm'⟩, hse⟩ := hatt
  have hp : permOK 13 (perms.getD pid 0) = true := by
    rw [List.getD_eq_getElem _ _ hpid]
    exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
  set g := posEquiv (by norm_num : 0 < 13) hp with hg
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


/-! ### Exact-target terminal rows -/

def supExact (target : ℕ) (bs : List ℕ) : Bool := decide (popc (supBits bs) = target)

def termRowT (target : ℕ) (core candL : List ℕ) (t : List ℕ) : TW → Bool
  | .none => !supExact target (blocksOf core candL t)
  | .t0 w packed => termRowOK 13 w (blocksOf core candL t) packed
  | .t1 packed ov => E19TerminalScan.checkType1 (blocksOf core candL t) packed ov

def termOKT (target : ℕ) (core candL : List ℕ) : List (List ℕ) → List TW → Bool
  | [], [] => true
  | t :: ts, w :: ws => termRowT target core candL t w && termOKT target core candL ts ws
  | _, _ => false

theorem termRowT_sound {target : ℕ} {core candL : List ℕ} {t : List ℕ} {w : TW}
    (h : termRowT target core candL t w = true) (hb : supExact target (blocksOf core candL t) = true) :
    Colored (stateOf core candL t) := by
  cases w with
  | none => simp [termRowT, hb] at h
  | t0 w packed => exact E19AtomicMask.termRow_sound (by norm_num) h
  | t1 packed ov => exact checkType1_sound h

theorem termOKT_sound {target : ℕ} {core candL : List ℕ} :
    ∀ {keys : List (List ℕ)} {terms : List TW}, termOKT target core candL keys terms = true →
    ∀ {t : List ℕ}, t ∈ keys → supExact target (blocksOf core candL t) = true →
      Colored (stateOf core candL t)
  | [], _, _, t, ht, _ => by simp at ht
  | _ :: _, [], h, _, _, _ => by simp [termOKT] at h
  | k :: ks, w :: ws, h, t, ht, hb => by
    simp only [termOKT, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact termRowT_sound h.1 hb
    · exact termOKT_sound h.2 ht' hb


theorem satOKTarget_append (target : ℕ) (core candL : List ℕ) (candC : List (ℕ × ℕ)) (perms : List ℕ)
    (mem : List ℕ → Bool) (xs ys : List (List ℕ × List (ℕ × List ℕ)))
    (hx : satOKTarget target core candL candC perms mem xs = true)
    (hy : satOKTarget target core candL candC perms mem ys = true) :
    satOKTarget target core candL candC perms mem (xs ++ ys) = true := by
  unfold satOKTarget at hx hy ⊢
  rw [List.all_append, hx, hy]
  rfl

end E19SatTarget
