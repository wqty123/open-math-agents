import E19m.SIUnionStepInterface

/-!
Rows-as-keys union scan interface prototype.

This is a semantic counterpart of the SPEC-v2 checker: catalog nodes and membership
are canonical row-mask lists, not candidate-index insertion chains.  Since `stateOf`
is a finset, insertion order is not part of the semantic state.
-/

namespace E19SIUnionRowsStepInterface

open Finset E19Atomic E19AtomicMask E19Sat
open SizeInterMaximality E19SISatStepInterface

/-- Insert one row mask in ascending numeric order. -/
def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedNat x ys

/-- Canonical ascending row order used by SPEC v2. -/
def sortNatList : List Nat → List Nat
  | [] => []
  | x :: xs => insertSortedNat x (sortNatList xs)

theorem mem_insertSortedNat (x z : Nat) : ∀ ys : List Nat,
    z ∈ insertSortedNat x ys ↔ z = x ∨ z ∈ ys
  | [] => by simp [insertSortedNat]
  | y :: ys => by
    unfold insertSortedNat
    by_cases hxy : x ≤ y
    · simp [hxy]
    · simp [hxy, mem_insertSortedNat x z ys]
      constructor
      · rintro (rfl | rfl | hz)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hz)
      · rintro (rfl | rfl | hz)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hz)

theorem mem_sortNatList (z : Nat) : ∀ xs : List Nat,
    z ∈ sortNatList xs ↔ z ∈ xs
  | [] => by simp [sortNatList]
  | x :: xs => by
    simp [sortNatList, mem_insertSortedNat, mem_sortNatList z xs]

theorem toFinset_sortNatList (xs : List Nat) :
    (sortNatList xs).toFinset = xs.toFinset := by
  ext z
  simp [mem_sortNatList]

/-- SPEC v2: canonical child rows are fully derived from the stored permutation index. -/
def deriveChildRows (perms : List Nat) (bs : List Nat) (b pid : Nat) : List Nat :=
  sortNatList ((b :: bs).map (applyMaskPos 13 (perms.getD pid 0)))

/-- SPEC v2 internal-edge witness check: only the permutation index is stored. -/
def attemptOKDerived (perms : List Nat) (mem : List Nat → Bool) (bs : List Nat) (b pid : Nat) : Bool :=
  decide (pid < perms.length) && mem (deriveChildRows perms bs b pid)

/-- Fixed-order union-stream consumer with perm-index-only internal witnesses. -/
def checkNodeScanStream2 (perms : List Nat) (mem : List Nat → Bool) (bs : List Nat)
    (quickScan : List Nat → (Nat × Nat) → Bool) :
    List (Nat × Nat) → List Nat → Bool
  | [], ws => ws.isEmpty
  | bc :: cs, ws =>
    if quickScan bs bc then
      if costL bs + bc.2 ≤ 21 then
        match ws with
        | pid :: ws' => attemptOKDerived perms mem bs bc.1 pid &&
            checkNodeScanStream2 perms mem bs quickScan cs ws'
        | [] => false
      else
        (E19ValidBlocksBitsReflection.validBlocksBits (bc.1 :: bs) && decide (22 ≤ costL (bc.1 :: bs))) &&
          checkNodeScanStream2 perms mem bs quickScan cs ws
    else checkNodeScanStream2 perms mem bs quickScan cs ws

theorem checkNodeScanStream2_sound {perms : List Nat} {mem : List Nat → Bool} {bs : List Nat}
    {quickScan : List Nat → (Nat × Nat) → Bool} :
    ∀ (cs : List (Nat × Nat)) (ws : List Nat),
      checkNodeScanStream2 perms mem bs quickScan cs ws = true →
      ∀ bc ∈ cs, quickScan bs bc = true → costL bs + bc.2 ≤ 21 →
        ∃ pid, attemptOKDerived perms mem bs bc.1 pid = true := by
  intro cs
  induction cs with
  | nil => intro _ _ b hb; simp at hb
  | cons c cs ih =>
    intro ws h b hb hq hc
    unfold checkNodeScanStream2 at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [if_pos hq, if_pos hc] at h
      cases ws with
      | nil => exact absurd h (by simp)
      | cons pid ws' =>
        simp only [Bool.and_eq_true] at h
        exact ⟨pid, h.1⟩
    · by_cases hqc : quickScan bs c = true
      · rw [if_pos hqc] at h
        by_cases hcc : costL bs + c.2 ≤ 21
        · rw [if_pos hcc] at h
          cases ws with
          | nil => exact absurd h (by simp)
          | cons pid ws' =>
            simp only [Bool.and_eq_true] at h
            exact ih ws' h.2 b hb' hq hc
        · rw [if_neg hcc] at h
          simp only [Bool.and_eq_true] at h
          exact ih ws h.2 b hb' hq hc
      · rw [if_neg hqc] at h
        exact ih ws h b hb' hq hc

/-- Rows-as-keys catalog checker for the empty-core SS01 scan. -/
def satOKScanStreamRows (candC : List (Nat × Nat)) (perms : List Nat) (mem : List Nat → Bool)
    (nodes : List (List Nat × List Nat)) : Bool :=
  decide (candC = candCost (candList [])) &&
    nodes.all fun nw =>
      E19ValidBlocksBitsReflection.validBlocksBits nw.1 &&
        checkNodeScanStream2 perms mem nw.1
          (fun bs bc => E19QuickScanMaskReflection.quickScanMask bs bc.1)
          candC nw.2

/-- One internal scan step from a rows-as-keys catalog node. -/
theorem sat_step_scanStreamRows {candC : List (Nat × Nat)}
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List Nat)}
    (hsat : satOKScanStreamRows candC perms mem nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (bs : List Nat) (ws : List Nat) (hws : (bs, ws) ∈ nodes)
    (B : Finset (Fin 13))
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK (bs.toFinset.image (decode 13)) B)
    (hcost : costL bs + costof (popc (encode B)) ≤ 21) :
    ∃ rows', mem rows' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      rows'.toFinset.image (decode 13) =
        img e' (insert B (bs.toFinset.image (decode 13))) := by
  classical
  unfold satOKScanStreamRows at hsat
  rw [Bool.and_eq_true] at hsat
  have hcc : candC = candCost (candList []) := of_decide_eq_true hsat.1
  have hnode := (List.all_eq_true.mp hsat.2) (bs,ws) hws
  rw [Bool.and_eq_true] at hnode
  obtain ⟨hvalid, hchk⟩ := hnode
  have hwf : wfBlocks bs = true := by
    simp only [E19ValidBlocksBitsReflection.validBlocksBits, Bool.and_eq_true] at hvalid
    exact hvalid.1.1.1
  have hqscan : E19QuickScanMaskReflection.quickScanMask bs (encode B) = true :=
    (E19QuickScanMaskReflection.quickScanMask_iff_scanInsertionOK hwf B).mpr hscan
  have hlegalbits : legalBits bs (encode B) = true := by
    unfold E19QuickScanMaskReflection.quickScanMask at hqscan
    rw [Bool.and_eq_true, Bool.and_eq_true] at hqscan
    exact hqscan.1.1
  have hin : encode B ∈ candList [] := mem_candList (legalBits_core hlegalbits)
  have hinC : (encode B, costof (popc (encode B))) ∈ candC := by
    rw [hcc]
    exact List.mem_map.mpr ⟨encode B, hin, rfl⟩
  obtain ⟨pid, hatt⟩ := checkNodeScanStream2_sound candC ws hchk _ hinC hqscan hcost
  simp only [attemptOKDerived, Bool.and_eq_true, decide_eq_true_eq] at hatt
  obtain ⟨hpid, hm'⟩ := hatt
  have hp : permOK 13 (perms.getD pid 0) = true := by
    rw [List.getD_eq_getElem _ _ hpid]
    exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
  set g := posEquiv (by norm_num : 0 < 13) hp with hg
  set rows' := deriveChildRows perms bs (encode B) pid with hrows
  refine ⟨rows', hm', g, ?_⟩
  have hsorted : rows'.toFinset =
      (((encode B) :: bs).map (applyMaskPos 13 (perms.getD pid 0))).toFinset := by
    ext x
    simp [hrows, deriveChildRows, mem_sortNatList]
  calc rows'.toFinset.image (decode 13)
      = ((((encode B) :: bs).map (applyMaskPos 13 (perms.getD pid 0))).toFinset.image (decode 13)) := by
          rw [hsorted]
    _ = ((((encode B) :: bs).toFinset.image (decode 13)).image (Finset.map g.toEmbedding)) :=
          image_relabel (by norm_num : 0 < 13) hp _
    _ = img g (insert B (bs.toFinset.image (decode 13))) := by
          rw [List.toFinset_cons, image_insert, decode_encode]

#print axioms checkNodeScanStream2_sound
#print axioms sat_step_scanStreamRows

end E19SIUnionRowsStepInterface
