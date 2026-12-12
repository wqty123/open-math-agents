import E19m.LFCS13KCatD6
import E19m.LowcliqueForwardScanExecKeyTree
import E19m.LFCS13TKD6C5Data

open E19BS E19Atomic E19AtomicMask E19Sat
open E19LowcliqueForwardFast2 E19LowcliqueForwardScanExecKeyTree E19LowcliqueLegalCompute
open E19LowcliqueKeyTree E19LowcliqueForwardEvidence E19LowcliquePackReflection

namespace LFCTransKeyBenchD6Unroll

def relabelPackedUnrolled (w row stride : Nat) : Nat :=
  let x0 : Nat := 0
  let p0 := (w >>> (5*x0)) &&& 31
  let plane0 := row &&& (stride <<< x0)
  let shifted0 := if x0 ≤ p0 then plane0 <<< (p0-x0) else plane0 >>> (x0-p0)
  let x1 : Nat := 1
  let p1 := (w >>> (5*x1)) &&& 31
  let plane1 := row &&& (stride <<< x1)
  let shifted1 := if x1 ≤ p1 then plane1 <<< (p1-x1) else plane1 >>> (x1-p1)
  let acc1 := shifted0 ||| shifted1
  let x2 : Nat := 2
  let p2 := (w >>> (5*x2)) &&& 31
  let plane2 := row &&& (stride <<< x2)
  let shifted2 := if x2 ≤ p2 then plane2 <<< (p2-x2) else plane2 >>> (x2-p2)
  let acc2 := acc1 ||| shifted2
  let x3 : Nat := 3
  let p3 := (w >>> (5*x3)) &&& 31
  let plane3 := row &&& (stride <<< x3)
  let shifted3 := if x3 ≤ p3 then plane3 <<< (p3-x3) else plane3 >>> (x3-p3)
  let acc3 := acc2 ||| shifted3
  let x4 : Nat := 4
  let p4 := (w >>> (5*x4)) &&& 31
  let plane4 := row &&& (stride <<< x4)
  let shifted4 := if x4 ≤ p4 then plane4 <<< (p4-x4) else plane4 >>> (x4-p4)
  let acc4 := acc3 ||| shifted4
  let x5 : Nat := 5
  let p5 := (w >>> (5*x5)) &&& 31
  let plane5 := row &&& (stride <<< x5)
  let shifted5 := if x5 ≤ p5 then plane5 <<< (p5-x5) else plane5 >>> (x5-p5)
  let acc5 := acc4 ||| shifted5
  let x6 : Nat := 6
  let p6 := (w >>> (5*x6)) &&& 31
  let plane6 := row &&& (stride <<< x6)
  let shifted6 := if x6 ≤ p6 then plane6 <<< (p6-x6) else plane6 >>> (x6-p6)
  let acc6 := acc5 ||| shifted6
  let x7 : Nat := 7
  let p7 := (w >>> (5*x7)) &&& 31
  let plane7 := row &&& (stride <<< x7)
  let shifted7 := if x7 ≤ p7 then plane7 <<< (p7-x7) else plane7 >>> (x7-p7)
  let acc7 := acc6 ||| shifted7
  let x8 : Nat := 8
  let p8 := (w >>> (5*x8)) &&& 31
  let plane8 := row &&& (stride <<< x8)
  let shifted8 := if x8 ≤ p8 then plane8 <<< (p8-x8) else plane8 >>> (x8-p8)
  let acc8 := acc7 ||| shifted8
  let x9 : Nat := 9
  let p9 := (w >>> (5*x9)) &&& 31
  let plane9 := row &&& (stride <<< x9)
  let shifted9 := if x9 ≤ p9 then plane9 <<< (p9-x9) else plane9 >>> (x9-p9)
  let acc9 := acc8 ||| shifted9
  let x10 : Nat := 10
  let p10 := (w >>> (5*x10)) &&& 31
  let plane10 := row &&& (stride <<< x10)
  let shifted10 := if x10 ≤ p10 then plane10 <<< (p10-x10) else plane10 >>> (x10-p10)
  let acc10 := acc9 ||| shifted10
  let x11 : Nat := 11
  let p11 := (w >>> (5*x11)) &&& 31
  let plane11 := row &&& (stride <<< x11)
  let shifted11 := if x11 ≤ p11 then plane11 <<< (p11-x11) else plane11 >>> (x11-p11)
  let acc11 := acc10 ||| shifted11
  let x12 : Nat := 12
  let p12 := (w >>> (5*x12)) &&& 31
  let plane12 := row &&& (stride <<< x12)
  let shifted12 := if x12 ≤ p12 then plane12 <<< (p12-x12) else plane12 >>> (x12-p12)
  let acc12 := acc11 ||| shifted12
  acc12

def scanTrans (parentTargets terminalTargets : KeyTree) (rowP depth : Nat) (parent : List Nat)
    (parentCost cand targetBits a payload : Nat) : Bool :=
  let child := (cand :: parent).insertionSort (· ≤ ·)
  if a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 then
    actionNegativeEvidenceOK child (costof (popc cand) + parentCost) a payload
  else if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    match lookup targets ti with
    | some key => permMaskOK w && decide (key = packL (sortNats (unpackP (relabelPackedUnrolled w (childOfP rowP cand depth) (strideMask (depth+1))) (depth+1))))
    | none => false
  else false

def consumeTrans (parentTargets terminalTargets : KeyTree)
    (rowP depth cost targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let parent := unpackP rowP depth
    let cand := candAt si
    let (a,s1) := E19BS.get s 4
    let (payload,s2) := E19BS.get s1 (E19LowcliqueForwardScanExec.certPayloadWidth targetBits a)
    if scanTrans parentTargets terminalTargets rowP depth parent cost cand targetBits a payload then
      consumeTrans parentTargets terminalTargets rowP depth cost targetBits sis s2
    else (false, s2)

def checkRowsTrans (parentTargets terminalTargets : KeyTree)
    (depth targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | rowP :: rows, s =>
    let parent := unpackP rowP depth
    let (ok,s1) := consumeTrans parentTargets terminalTargets rowP depth (costL parent) targetBits (legalIndicesC parent (costL parent)) s
    if ok then checkRowsTrans parentTargets terminalTargets depth targetBits rows s1 else (false,s1)

set_option maxHeartbeats 40000000 in
theorem trans_rows_unroll : (checkRowsTrans LFCS13KCatD6.parentTargetsKeyTree LFCS13KCatD6.terminalTargetsKeyTree 6 LFCS13KCatD6.targetBits LFCS13TKD6C5Data.rowPs LFCS13TKD6C5Data.streamRows).1 = true := by
  decide +kernel
#print axioms trans_rows

end LFCTransKeyBenchD6Unroll
