import E19m.SIUnionStepInterface

namespace E19ScanStreamV2MicroTests

open Finset E19Atomic E19AtomicMask E19Sat

/-- Insert one row mask in ascending numeric order. -/
def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedNat x ys

/-- Canonical ascending row order used by SPEC v2. -/
def sortNatList (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => insertSortedNat x acc) []

/-- SPEC v2: canonical child rows are fully derived from the stored permutation index. -/
def deriveChildRows (perms : List Nat) (bs : List Nat) (b pid : Nat) : List Nat :=
  sortNatList ((b :: bs).map (applyMaskPos 13 (perms.getD pid 0)))

/-- SPEC v2 internal-edge witness check: only the permutation index is stored. -/
def attemptOKDerived (perms : List Nat) (mem : List Nat → Bool) (bs : List Nat) (b pid : Nat) : Bool :=
  decide (pid < perms.length) && mem (deriveChildRows perms bs b pid)

/-- Final union-stream scan consumer with perm-index-only internal witnesses. -/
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

-- Parent 3158 and its two distinct canonical internal-child row families.
def rows3158 : List Nat := [7, 56, 193, 330, 769, 1033]
def rows3158a : List Nat := [7, 56, 193, 330, 652, 769, 1033]
def rows3158b : List Nat := [7, 56, 193, 330, 769, 1033, 6161]
def perms3158 : List Nat := [0xc5a928398a418820, 0xc5a9283988518820]
def widx3158 : List Nat := [0, 0, 1]
def mem3158rows (rows : List Nat) : Bool :=
  decide (rows = rows3158) || decide (rows = rows3158a) || decide (rows = rows3158b)

-- Parent 1877 has one terminal child and consumes no witness.
def rows1877 : List Nat := [7, 56, 193, 330, 769, 3081]
def perms1877 : List Nat := [0xc5a928398a418820]

theorem parent3158_validBlocks :
    E19ValidBlocksBitsReflection.validBlocksBits rows3158 = true := by
  decide +kernel

theorem parent1877_validBlocks :
    E19ValidBlocksBitsReflection.validBlocksBits rows1877 = true := by
  decide +kernel

theorem derived3158_type0_first :
    deriveChildRows perms3158 rows3158 652 0 = rows3158a := by
  decide +kernel

theorem derived3158_type0_second :
    deriveChildRows perms3158 rows3158 6161 0 = rows3158b := by
  decide +kernel

theorem derived3158_reference :
    deriveChildRows perms3158 rows3158 6177 1 = rows3158b := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem micro3158_v2_stream_ok :
    checkNodeScanStream2 perms3158 mem3158rows rows3158
      (fun bs bc => E19QuickScanMaskReflection.quickScanMask bs bc.1)
      (candCost (candList [])) widx3158 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem micro1877_v2_stream_ok :
    checkNodeScanStream2 perms1877 (fun rows => decide (rows = rows1877)) rows1877
      (fun bs bc => E19QuickScanMaskReflection.quickScanMask bs bc.1)
      (candCost (candList [])) [] = true := by
  decide +kernel

#print axioms parent3158_validBlocks
#print axioms parent1877_validBlocks
#print axioms derived3158_type0_first
#print axioms derived3158_type0_second
#print axioms derived3158_reference
#print axioms micro3158_v2_stream_ok
#print axioms micro1877_v2_stream_ok

end E19ScanStreamV2MicroTests
