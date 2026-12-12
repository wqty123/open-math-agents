import E19m.CatalogIndexReflection
import E19m.SatCheckNodeWith
import Mathlib.Tactic

open Finset E19Atomic E19AtomicMask E19Sat
open SizeInterMaximality

namespace E19SISatStepInterface

/-- SI scan-local catalog checker.  Unlike the old weighted checker, candidate
acceptance is exactly `quickScanMask`, so only SI-maximal legal insertions consume
witness rows. -/
def satOKSI (core candL : List ℕ) (candC : List (ℕ × ℕ)) (perms : List Nat)
    (mem : List Nat → Bool) (nodes : List (List Nat × List (Nat × List Nat))) : Bool :=
  decide (candC = candCost candL) &&
    nodes.all fun nw =>
      E19CatalogIndexReflection.scanNodeValid core candL nw.1 &&
        E19SatCheckNodeWith.checkNodeSI core candL perms mem
          (blocksOf core candL nw.1) candC nw.2

/-- Representative-level SI saturation step.  This is exactly the shape needed by
`BatchScanCertificate.hlane`: the input family is the representative itself, so no
inverse-orbit or permutation-invariance theorem for the scan predicate is needed. -/
theorem sat_step_SI_representative {core candL : List ℕ} {candC : List (ℕ × ℕ)}
    {perms : List ℕ} {mem : List Nat → Bool}
    {nodes : List (List ℕ × List (ℕ × List ℕ))}
    (hsat : satOKSI core candL candC perms mem nodes = true)
    (hc : candL = candList core)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ ws, (t, ws) ∈ nodes)
    (t : List ℕ) (ht : mem t = true)
    (B : Finset (Fin 13))
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK (stateOf core candL t) B) :
    ∃ t', mem t' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      stateOf core candL t' = img e' (insert B (stateOf core candL t)) := by
  classical
  unfold satOKSI at hsat
  rw [Bool.and_eq_true] at hsat
  have hcc : candC = candCost candL := of_decide_eq_true hsat.1
  obtain ⟨ws, hws⟩ := hmem t ht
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
#print axioms sat_step_SI_representative

end E19SISatStepInterface
