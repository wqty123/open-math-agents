import E19m.SIUnionStepInterface

namespace E19UnifiedMicro1877

open Finset E19Atomic E19AtomicMask E19Sat
open E19SISatStepInterface E19SIUnionStepInterface

def t1877 : List Nat := [0, 34, 141, 241, 490, 1340]
def c7_56_193_330_652_769_3081 : List Nat := [0, 34, 141, 241, 438, 490, 1340]

def microPerms : List Nat :=
  [0xc5a928398a418820]

def wsP : List (Nat × List Nat) :=
  [(0, c7_56_193_330_652_769_3081)]

def microNodes : List (List Nat × List (Nat × List Nat)) :=
  [(t1877, wsP)]

def memMicro (t : List Nat) : Bool :=
  decide (t = c7_56_193_330_652_769_3081)

theorem micro_rows :
    blocksOf [] (candList []) t1877 = [7, 56, 193, 330, 769, 3081] := by
  decide +kernel

theorem rows_c7_56_193_330_652_769_3081 :
    blocksOf [] (candList []) c7_56_193_330_652_769_3081 = [7, 56, 193, 330, 652, 769, 3081] := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem micro_hsat :
    satOKSI [] (candList []) (candCost (candList []))
      microPerms memMicro microNodes = true := by
  decide +kernel

theorem micro_hperm : microPerms.all (permOK 13) = true := by
  decide +kernel

theorem micro_scan_step (B : Finset (Fin 13))
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK
      (stateOf [] (candList []) t1877) B) :
    ∃ t', memMicro t' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      stateOf [] (candList []) t' =
        img e' (insert B (stateOf [] (candList []) t1877)) :=
  sat_step_SI_node_entry micro_hsat rfl micro_hperm t1877 wsP (by simp [microNodes]) B hscan

#print axioms micro_scan_step
#print axioms micro_hsat

end E19UnifiedMicro1877
