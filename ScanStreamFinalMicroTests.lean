import E19m.SIUnionStepInterface

namespace E19ScanStreamFinalMicroTests

open Finset E19Atomic E19AtomicMask E19Sat

/-- Final union-stream terminal local oracle. -/
def terminalRowOK (bs : List Nat) : Bool :=
  E19ValidBlocksBitsReflection.validBlocksBits bs && decide (22 ≤ costL bs)

/-- Exact fixed-order scanstream consumer: internal passes consume exactly one
witness; terminal passes consume none and are validated locally. -/
def checkNodeScanStream (candL perms : List Nat) (mem : List Nat → Bool) (bs : List Nat)
    (quickScan : List Nat → (Nat × Nat) → Bool) :
    List (Nat × Nat) → List (Nat × List Nat) → Bool
  | [], ws => ws.isEmpty
  | bc :: cs, ws =>
    if quickScan bs bc then
      if costL bs + bc.2 ≤ 21 then
        match ws with
        | w :: ws' => attemptOK [] candL perms mem bs bc.1 w &&
            checkNodeScanStream candL perms mem bs quickScan cs ws'
        | [] => false
      else
        terminalRowOK (bc.1 :: bs) &&
          checkNodeScanStream candL perms mem bs quickScan cs ws
    else checkNodeScanStream candL perms mem bs quickScan cs ws

-- UnifiedMicro3158 data: three internal children.
def t3158 : List Nat := [0, 34, 141, 241, 490, 586]
def c3158a : List Nat := [0, 34, 141, 241, 438, 490, 586]
def c3158b : List Nat := [0, 34, 141, 241, 490, 586, 2072]
def perms3158 : List Nat := [0xc5a928398a418820, 0xc5a9283988518820]
def ws3158 : List (Nat × List Nat) := [(0, c3158a), (0, c3158b), (1, c3158b)]
def mem3158 (t : List Nat) : Bool :=
  decide (t = t3158) || decide (t = c3158a) || decide (t = c3158b)

-- UnifiedMicro1877 data: one terminal child, no witness rows.
def t1877 : List Nat := [0, 34, 141, 241, 490, 1340]
def perms1877 : List Nat := [0xc5a928398a418820]


theorem parent3158_validBlocks :
    E19ValidBlocksBitsReflection.validBlocksBits (blocksOf [] (candList []) t3158) = true := by
  decide +kernel

theorem parent1877_validBlocks :
    E19ValidBlocksBitsReflection.validBlocksBits (blocksOf [] (candList []) t1877) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem micro3158_final_stream_ok :
    checkNodeScanStream (candList []) perms3158 mem3158
      (blocksOf [] (candList []) t3158) (fun bs bc => E19QuickScanMaskReflection.quickScanMask bs bc.1)
      (candCost (candList [])) ws3158 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem micro1877_final_stream_ok :
    checkNodeScanStream (candList []) perms1877 (fun t => decide (t = t1877))
      (blocksOf [] (candList []) t1877) (fun bs bc => E19QuickScanMaskReflection.quickScanMask bs bc.1)
      (candCost (candList [])) [] = true := by
  decide +kernel

#print axioms parent3158_validBlocks
#print axioms parent1877_validBlocks
#print axioms micro3158_final_stream_ok
#print axioms micro1877_final_stream_ok

end E19ScanStreamFinalMicroTests
