import E19m.Attempt

/-!
Representative-only anchored saturation checker (proofcert v6/v7 semantics).

This is a semantic/expanded prototype: grouping is recomputed from the candidate list, while
representatives are listed explicitly.  A bitstream checker can later replace the explicit list
by deterministic first-in-class iteration; the soundness bridge is the same.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19Direct E19GroupBits E19Attempt E19Quotient E19E2E

namespace E19SatQ

/-- `(representative mask, permutation index, target node)` for one unused-vertex class. -/
abbrev QW := ℕ × ℕ × List ℕ

def legalBC (ext : List ℕ) (cst b : ℕ) : Bool :=
  quickLegal ext cst (b, costof (popc b))

def idxsInClass (candL ext : List ℕ) (cst sup rep : ℕ) : List ℕ :=
  (List.range candL.length).filter fun a =>
    legalBC ext cst (candL.getD a 0) && sameUnused sup rep (candL.getD a 0)

/-- Some member of the representative's unused-vertex class has an exact catalog child. -/
def directOK (mem : List ℕ → Bool) (candL ext : List ℕ) (cst sup rep : ℕ) (t : List ℕ) : Bool :=
  (idxsInClass candL ext cst sup rep).any fun a => mem (insertSorted a t)

def groupOK (core candL perms : List ℕ) (mem : List ℕ → Bool)
    (bs ext : List ℕ) (cst sup : ℕ) (t : List ℕ) (g : QW) : Bool :=
  directOK mem candL ext cst sup g.1 t ||
    attemptOK core candL perms mem bs g.1 (g.2.1, g.2.2)

/-- Every legal candidate mask is represented by at least one listed group. -/
def completeQ (candL ext : List ℕ) (cst sup : ℕ) (groups : List QW) : Bool :=
  (List.range candL.length).all fun a =>
    if legalBC ext cst (candL.getD a 0) then
      groups.any fun g => sameUnused sup g.1 (candL.getD a 0)
    else true

def checkNodeQ (core candL perms : List ℕ) (mem : List ℕ → Bool)
    (bs ext : List ℕ) (cst sup : ℕ) (t : List ℕ) (groups : List QW) : Bool :=
  completeQ candL ext cst sup groups &&
    groups.all (groupOK core candL perms mem bs ext cst sup t)

theorem directOK_sound {mem : List ℕ → Bool} {candL ext : List ℕ}
    {cst sup rep : ℕ} {t : List ℕ}
    (h : directOK mem candL ext cst sup rep t = true) :
    ∃ j child, child = insertSorted j t ∧ mem child = true ∧
      legalBC ext cst (candL.getD j 0) = true ∧
      sameUnused sup rep (candL.getD j 0) = true := by
  unfold directOK at h
  rw [List.any_eq_true] at h
  obtain ⟨j, hj, hm⟩ := h
  unfold idxsInClass at hj
  rw [List.mem_filter] at hj
  obtain ⟨hjrange, hjcond⟩ := hj
  simp only [Bool.and_eq_true] at hjcond
  exact ⟨j, insertSorted j t, rfl, hm, hjcond.1, hjcond.2⟩

/-- Main per-node soundness of the representative-only quotient checker.  The conclusion is
exactly the saturation-step coverage of the decoded candidate `b` in catalog coordinates. -/
theorem checkNodeQ_sound {core candL perms : List ℕ} {mem : List ℕ → Bool}
    {bs ext : List ℕ} {cst sup : ℕ} {t : List ℕ} {groups : List QW}
    (hchk : checkNodeQ core candL perms mem bs ext cst sup t groups = true)
    (hperm : perms.all (permOK 13) = true)
    (hsup : decode 13 sup = (bs.toFinset.image (decode 13)).biUnion id)
    (hbs : bs = blocksOf core candL t)
    {a : ℕ} (ha : a < candL.length)
    (hlegal : legalBC ext cst (candL.getD a 0) = true) :
    ∃ t', mem t' = true ∧ ∃ e : Fin 13 ≃ Fin 13,
      stateOf core candL t' =
        img e (insert (decode 13 (candL.getD a 0)) (bs.toFinset.image (decode 13))) := by
  classical
  simp only [checkNodeQ, Bool.and_eq_true] at hchk
  obtain ⟨hcomp, hgroups⟩ := hchk
  have hall := List.all_eq_true.mp hcomp a (List.mem_range.2 ha)
  rw [if_pos hlegal] at hall
  rw [List.any_eq_true] at hall
  obtain ⟨⟨rep, pid, tw⟩, hgmem, hsame_rt⟩ := hall
  have hgcheck := List.all_eq_true.mp hgroups (rep, pid, tw) hgmem
  simp only [groupOK, Bool.or_eq_true] at hgcheck
  rcases hgcheck with hdirect | hwit
  · obtain ⟨j, child, hchild, hmchild, _hlegalj, hsame_rj⟩ := directOK_sound hdirect
    subst hchild
    have hstate_direct : stateOf core candL (insertSorted j t) =
        insert (decode 13 (candL.getD j 0)) (bs.toFinset.image (decode 13)) := by
      rw [hbs]
      exact stateOf_insertSorted core candL j t
    have hsame_jt : sameUnused sup (candL.getD j 0) (candL.getD a 0) = true :=
      sameUnused_trans (sameUnused_symm hsame_rj) hsame_rt
    obtain ⟨e, he⟩ := transport_rep_state_sameUnused hsup hstate_direct hsame_jt
    exact ⟨insertSorted j t, hmchild, e, he⟩
  · have hpidlt : pid < perms.length := by
      simp only [attemptOK, Bool.and_eq_true, decide_eq_true_eq] at hwit
      exact hwit.1.1
    have hp : permOK 13 (perms.getD pid 0) = true := by
      rw [List.getD_eq_getElem _ _ hpidlt]
      exact List.all_eq_true.mp hperm _ (List.getElem_mem hpidlt)
    obtain ⟨hmw, hstatew⟩ := attemptOK_sound hwit hp
    obtain ⟨e, he⟩ := transport_rep_step_sameUnused hsup hstatew hsame_rt
    exact ⟨tw, hmw, e, he⟩


/-- Whole-catalog Boolean check for the representative-only format. -/
def satQOK (core candL perms : List ℕ) (mem : List ℕ → Bool)
    (nodes : List (List ℕ × List QW)) : Bool :=
  nodes.all fun nw =>
    let bs := blocksOf core candL nw.1
    wfBlocks bs &&
      checkNodeQ core candL perms mem bs (nw.1.map (fun a => candL.getD a 0))
        (costL bs) (supBits bs) nw.1 nw.2

theorem satQOK_append (core candL perms : List ℕ) (mem : List ℕ → Bool)
    (xs ys : List (List ℕ × List QW)) :
    satQOK core candL perms mem (xs ++ ys) =
      (satQOK core candL perms mem xs && satQOK core candL perms mem ys) := by
  simp [satQOK, List.all_append]

theorem insert_img (e : Fin 13 ≃ Fin 13) (B : Finset (Fin 13)) (W : Fam) :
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

/-- Representative-only saturation checker ⇒ abstract saturation step. -/
theorem satQ_step {core candL perms : List ℕ}
    {mem : List ℕ → Bool} {nodes : List (List ℕ × List QW)}
    (hsat : satQOK core candL perms mem nodes = true) (hc : candL = candList core)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ gs, (t, gs) ∈ nodes)
    (t : List ℕ) (ht : mem t = true) (e : Fin 13 ≃ Fin 13)
    (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13))
    (hW : stateOf core candL t = img e W) (hL : Legal W B) :
    ∃ t', mem t' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      stateOf core candL t' = img e' (insert B W) := by
  classical
  obtain ⟨gs, hgs⟩ := hmem t ht
  have hnode := List.all_eq_true.mp hsat _ hgs
  simp only [Bool.and_eq_true] at hnode
  obtain ⟨hwf, hchk⟩ := hnode
  set bs := blocksOf core candL t with hbsdef
  have hL1 : Legal (bs.toFinset.image (decode 13)) (B.map e.toEmbedding) := by
    have := legal_img (e := e) hL
    rw [← hW] at this
    change Legal (stateOf core candL t) (B.map e.toEmbedding) at this
    exact this
  have hlb := legalBits_of_legal hwf hL1
  set b := encode (B.map e.toEmbedding)
  have hin : b ∈ candL := by
    rw [hc]
    exact mem_candList (legalBits_core hlb)
  obtain ⟨a, ha, hget⟩ := List.mem_iff_getElem.mp hin
  have hgetD : candL.getD a 0 = b := by
    rw [List.getD_eq_getElem _ _ ha, hget]
  have hquick0 := quickLegal_of_legalBits hlb
  have hlegal : legalBC (t.map (fun z => candL.getD z 0)) (costL bs) (candL.getD a 0) = true := by
    rw [hgetD]
    exact hquick0
  have hsup : decode 13 (supBits bs) = (bs.toFinset.image (decode 13)).biUnion id :=
    decode_supBits bs
  obtain ⟨t', hm', e2, h2⟩ := checkNodeQ_sound hchk hperm hsup rfl ha hlegal
  refine ⟨t', hm', e.trans e2, ?_⟩
  have hinsert : insert (decode 13 (candL.getD a 0)) (bs.toFinset.image (decode 13)) =
      img e (insert B W) := by
    rw [hgetD]
    change insert (decode 13 b) (stateOf core candL t) = img e (insert B W)
    rw [decode_encode, hW]
    exact insert_img e B W
  rw [h2, hinsert]
  exact img_img e2 e (insert B W)

end E19SatQ
