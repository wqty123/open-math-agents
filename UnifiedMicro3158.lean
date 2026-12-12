import E19m.SIUnionStepInterface

namespace E19UnifiedMicro3158

open Finset E19Atomic E19AtomicMask E19Sat
open E19SISatStepInterface E19SIUnionStepInterface

def t3158 : List Nat := [0, 34, 141, 241, 490, 586]
def c7_56_193_330_652_769_1033 : List Nat := [0, 34, 141, 241, 438, 490, 586]
def c7_56_193_330_769_1033_6161 : List Nat := [0, 34, 141, 241, 490, 586, 2072]

def microPerms : List Nat :=
  [0xc5a928398a418820, 0xc5a9283988518820]

def wsP : List (Nat × List Nat) :=
  [(0, c7_56_193_330_652_769_1033), (0, c7_56_193_330_769_1033_6161), (1, c7_56_193_330_769_1033_6161)]

def microNodes : List (List Nat × List (Nat × List Nat)) :=
  [(t3158, wsP)]

def memMicro (t : List Nat) : Bool :=
  decide (t = c7_56_193_330_652_769_1033) || decide (t = c7_56_193_330_769_1033_6161)

theorem micro_rows :
    blocksOf [] (candList []) t3158 = [7, 56, 193, 330, 769, 1033] := by
  decide +kernel

theorem rows_c7_56_193_330_652_769_1033 :
    blocksOf [] (candList []) c7_56_193_330_652_769_1033 = [7, 56, 193, 330, 652, 769, 1033] := by
  decide +kernel

theorem rows_c7_56_193_330_769_1033_6161 :
    blocksOf [] (candList []) c7_56_193_330_769_1033_6161 = [7, 56, 193, 330, 769, 1033, 6161] := by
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
      (stateOf [] (candList []) t3158) B) :
    ∃ t', memMicro t' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      stateOf [] (candList []) t' =
        img e' (insert B (stateOf [] (candList []) t3158)) :=
  sat_step_SI_node_entry micro_hsat rfl micro_hperm t3158 wsP (by simp [microNodes]) B hscan

#print axioms micro_scan_step
#print axioms micro_hsat

end E19UnifiedMicro3158
