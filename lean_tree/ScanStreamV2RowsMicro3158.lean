import SIUnionRowsStepInterface

namespace E19ScanStreamV2RowsMicro3158

open Finset E19Atomic E19AtomicMask E19Sat
open E19SIUnionRowsStepInterface

def rows3158 : List Nat := [7, 56, 193, 330, 769, 1033]
def rows3158a : List Nat := [7, 56, 193, 330, 652, 769, 1033]
def rows3158b : List Nat := [7, 56, 193, 330, 769, 1033, 6161]
def perms3158 : List Nat := [0xc5a928398a418820, 0xc5a9283988518820]
def widx3158 : List Nat := [0, 0, 1]
def mem3158rows (rows : List Nat) : Bool :=
  decide (rows = rows3158) || decide (rows = rows3158a) || decide (rows = rows3158b)
def nodes3158 : List (List Nat × List Nat) := [(rows3158, widx3158)]

theorem perms3158_ok : perms3158.all (permOK 13) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem nodes3158_sat :
    satOKScanStreamRows (candCost (candList [])) perms3158 mem3158rows nodes3158 = true := by
  decide +kernel

theorem rows3158_wf : wfBlocks rows3158 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem scan652_quick :
    E19QuickScanMaskReflection.quickScanMask rows3158 652 = true := by
  decide +kernel

theorem scan652_semantic :
    E19SIScanInsertionBridge.SIScanInsertionOK
      (rows3158.toFinset.image (decode 13)) (decode 13 652) := by
  have hq := scan652_quick
  rw [← encode_decode (by norm_num : 652 < 2 ^ 13)] at hq
  exact (E19QuickScanMaskReflection.quickScanMask_iff_scanInsertionOK rows3158_wf _).mp hq

set_option maxRecDepth 1000000 in
theorem micro3158_semantic_step :
    ∃ rows', mem3158rows rows' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      rows'.toFinset.image (decode 13) =
        img e' (insert (decode 13 652) (rows3158.toFinset.image (decode 13))) := by
  apply sat_step_scanStreamRows nodes3158_sat perms3158_ok rows3158 widx3158 _ _ scan652_semantic
  · rw [encode_decode (by norm_num : 652 < 2 ^ 13)]
    decide +kernel
  · exact List.mem_cons_self

#print axioms nodes3158_sat
#print axioms scan652_semantic
#print axioms micro3158_semantic_step

end E19ScanStreamV2RowsMicro3158
