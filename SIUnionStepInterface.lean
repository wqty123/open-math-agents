import E19m.SISatStepInterface

namespace E19SIUnionStepInterface

open Finset E19Atomic E19AtomicMask E19Sat
open SizeInterMaximality E19SISatStepInterface

/-- One scan step from an explicitly supplied catalog node entry.

Unlike `sat_step_SI_representative`, this does not require every `mem`-true row to
be a scan node.  Therefore `mem` may be the union of internal catalog rows and
terminal witness rows; terminal rows need not participate in `nodes`. -/
theorem sat_step_SI_node_entry {core candL : List ℕ} {candC : List (ℕ × ℕ)}
    {perms : List ℕ} {mem : List Nat → Bool}
    {nodes : List (List ℕ × List (ℕ × List ℕ))}
    (hsat : satOKSI core candL candC perms mem nodes = true)
    (hc : candL = candList core)
    (hperm : perms.all (permOK 13) = true)
    (t : List ℕ) (ws : List (ℕ × List ℕ)) (hws : (t, ws) ∈ nodes)
    (B : Finset (Fin 13))
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK (stateOf core candL t) B) :
    ∃ t', mem t' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      stateOf core candL t' = img e' (insert B (stateOf core candL t)) := by
  classical
  unfold satOKSI at hsat
  rw [Bool.and_eq_true] at hsat
  have hcc : candC = candCost candL := of_decide_eq_true hsat.1
  have hnode := (List.all_eq_true.mp hsat.2) (t,ws) hws
  rw [Bool.and_eq_true] at hnode
  obtain ⟨hvalidnode, hchk⟩ := hnode
  have hwf := E19CatalogIndexReflection.wfBlocks_blocksOf_of_scanNodeValid hvalidnode
  set bs := blocksOf core candL t with hbs
  have hstate : stateOf core candL t = bs.toFinset.image (decode 13) := by
    unfold stateOf
    rw [hbs]
  have hscanRep : E19SIScanInsertionBridge.SIScanInsertionOK
      (bs.toFinset.image (decode 13)) B := by
    rwa [← hstate]
  have hqscan : E19QuickScanMaskReflection.quickScanMask bs (encode B) = true :=
    (E19QuickScanMaskReflection.quickScanMask_iff_scanInsertionOK hwf B).mpr hscanRep
  have hlegalbits : legalBits bs (encode B) = true := by
    unfold E19QuickScanMaskReflection.quickScanMask at hqscan
    rw [Bool.and_eq_true, Bool.and_eq_true] at hqscan
    exact hqscan.1.1
  have hin : encode B ∈ candL := by
    rw [hc]
    exact mem_candList (legalBits_core hlegalbits)
  have hinC : (encode B, costof (popc (encode B))) ∈ candC := by
    rw [hcc]
    exact List.mem_map.mpr ⟨encode B, hin, rfl⟩
  obtain ⟨⟨pid, t'⟩, hatt⟩ := E19SatCheckNodeWith.checkNodeSI_sound hchk hinC hqscan
  simp only [attemptOK, Bool.and_eq_true, decide_eq_true_eq] at hatt
  obtain ⟨⟨hpid, hm'⟩, hse⟩ := hatt
  have hp : permOK 13 (perms.getD pid 0) = true := by
    rw [List.getD_eq_getElem _ _ hpid]
    exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
  set g := posEquiv (by norm_num : 0 < 13) hp with hg
  refine ⟨t', hm', g, ?_⟩
  have h1 : stateOf core candL t' =
      (((encode B) :: bs).toFinset.image (decode 13)).image
        (Finset.map g.toEmbedding) := by
    unfold stateOf
    rw [← setEqB_toFinset hse, image_relabel]
  rw [h1, List.toFinset_cons, image_insert, decode_encode]
  have h2 : bs.toFinset.image (decode 13) = stateOf core candL t := hstate.symm
  rw [h2]

#print axioms sat_step_SI_node_entry

end E19SIUnionStepInterface
