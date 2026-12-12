import ScanStreamAlignedBridge

/-!
Alternative unified-stream interface in which every positively scanned insertion consumes
a membership/permutation witness, including cost-22/23 terminal children.

This is the scan-catalog architecture required when the endpoint covers all valid
families rather than only completable dense targets.
-/

namespace E19ScanStreamAllBranches

open Finset E19Atomic E19AtomicMask E19Sat
open SizeInterMaximality E19SISatStepInterface
open E19SIUnionRowsStepInterface E19ScanStreamAlignedBridge

/-- Unified-stream consumer whose witness list covers every positive-scan insertion. -/
def checkNodeScanStreamAll (perms : List Nat) (mem : List Nat → Bool) (bs : List Nat)
    (quickScan : List Nat → (Nat × Nat) → Bool) :
    List (Nat × Nat) → List Nat → Bool
  | [], ws => ws.isEmpty
  | bc :: cs, ws =>
    if quickScan bs bc then
      match ws with
      | pid :: ws' => attemptOKDerived perms mem bs bc.1 pid &&
          checkNodeScanStreamAll perms mem bs quickScan cs ws'
      | [] => false
    else checkNodeScanStreamAll perms mem bs quickScan cs ws

theorem checkNodeScanStreamAll_sound {perms : List Nat} {mem : List Nat → Bool} {bs : List Nat}
    {quickScan : List Nat → (Nat × Nat) → Bool} :
    ∀ (cs : List (Nat × Nat)) (ws : List Nat),
      checkNodeScanStreamAll perms mem bs quickScan cs ws = true →
      ∀ bc ∈ cs, quickScan bs bc = true →
        ∃ pid, attemptOKDerived perms mem bs bc.1 pid = true := by
  intro cs
  induction cs with
  | nil => intro _ _ b hb; simp at hb
  | cons c cs ih =>
    intro ws h b hb hq
    unfold checkNodeScanStreamAll at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [if_pos hq] at h
      cases ws with
      | nil => exact absurd h (by simp)
      | cons pid ws' =>
        simp only [Bool.and_eq_true] at h
        exact ⟨pid, h.1⟩
    · by_cases hqc : quickScan bs c = true
      · rw [if_pos hqc] at h
        cases ws with
        | nil => exact absurd h (by simp)
        | cons pid ws' =>
          simp only [Bool.and_eq_true] at h
          exact ih ws' h.2 b hb' hq
      · rw [if_neg hqc] at h
        exact ih ws h b hb' hq

/-- Rows-as-keys catalog checker for the all-insertion unified stream. -/
def satOKScanStreamRowsAll (candC : List (Nat × Nat)) (perms : List Nat) (mem : List Nat → Bool)
    (quickScan : List Nat → (Nat × Nat) → Bool)
    (nodes : List (List Nat × List Nat)) : Bool :=
  decide (candC = candCost (candList [])) &&
    nodes.all fun nw =>
      E19ValidBlocksBitsReflection.validBlocksBits nw.1 &&
        checkNodeScanStreamAll perms mem nw.1 quickScan candC nw.2

/-- One scan step from the all-insertion rows stream.  Unlike
`sat_step_scanStreamRowsWith`, there is no cost≤21 restriction: terminal children also
consume catalog witnesses. -/
theorem sat_step_scanStreamRowsAll {candC : List (Nat × Nat)}
    {perms : List Nat} {mem : List Nat → Bool}
    {quickScan : List Nat → (Nat × Nat) → Bool}
    {nodes : List (List Nat × List Nat)}
    (hsat : satOKScanStreamRowsAll candC perms mem quickScan nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hquickcomplete : ∀ bs x,
      E19ValidBlocksBitsReflection.validBlocksBits bs = true →
      E19SIScanInsertionBridge.SIScanInsertionOK (bs.toFinset.image (decode 13)) x →
        quickScan bs (encode x, costof (popc (encode x))) = true)
    (bs : List Nat) (ws : List Nat) (hws : (bs, ws) ∈ nodes)
    (B : Finset (Fin 13))
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK (bs.toFinset.image (decode 13)) B) :
    ∃ rows', mem rows' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      rows'.toFinset.image (decode 13) =
        img e' (insert B (bs.toFinset.image (decode 13))) := by
  classical
  unfold satOKScanStreamRowsAll at hsat
  rw [Bool.and_eq_true] at hsat
  have hcc : candC = candCost (candList []) := of_decide_eq_true hsat.1
  have hnode := (List.all_eq_true.mp hsat.2) (bs,ws) hws
  rw [Bool.and_eq_true] at hnode
  obtain ⟨hvalid, hchk⟩ := hnode
  have hwf : wfBlocks bs = true := by
    simp only [E19ValidBlocksBitsReflection.validBlocksBits, Bool.and_eq_true] at hvalid
    exact hvalid.1.1.1
  have hqscan : quickScan bs (encode B, costof (popc (encode B))) = true :=
    hquickcomplete bs B hvalid hscan
  have hlegalbits : legalBits bs (encode B) = true :=
    legalBits_of_legal hwf hscan.2.1
  have hin : encode B ∈ candList [] := mem_candList (legalBits_core hlegalbits)
  have hinC : (encode B, costof (popc (encode B))) ∈ candC := by
    rw [hcc]
    exact List.mem_map.mpr ⟨encode B, hin, rfl⟩
  obtain ⟨pid, hatt⟩ := checkNodeScanStreamAll_sound candC ws hchk _ hinC hqscan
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

#print axioms checkNodeScanStreamAll_sound
#print axioms sat_step_scanStreamRowsAll

end E19ScanStreamAllBranches
