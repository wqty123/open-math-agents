import E19m.LFCSemD2R0
import E19m.LowcliqueForwardSemanticScanPerm

open E19BS E19Sat E19LowcliqueForwardFast2 E19LowcliqueForwardSemanticScan E19LowcliqueForwardSemanticScanPerm E19LowcliqueLegalCompute E19LowcliqueForwardReflection E19AtomicMask

namespace LFCSemD2IsoSharedProf

def applyMaskPosSharedP (p0 : Nat) (p1 : Nat) (p2 : Nat) (p3 : Nat) (p4 : Nat) (p5 : Nat) (p6 : Nat) (p7 : Nat) (p8 : Nat) (p9 : Nat) (p10 : Nat) (p11 : Nat) (p12 : Nat) (b : Nat) : Nat :=
  let r0 := if b.testBit 0 then 0 ||| (1 <<< p0) else 0
  let r1 := if b.testBit 1 then r0 ||| (1 <<< p1) else r0
  let r2 := if b.testBit 2 then r1 ||| (1 <<< p2) else r1
  let r3 := if b.testBit 3 then r2 ||| (1 <<< p3) else r2
  let r4 := if b.testBit 4 then r3 ||| (1 <<< p4) else r3
  let r5 := if b.testBit 5 then r4 ||| (1 <<< p5) else r4
  let r6 := if b.testBit 6 then r5 ||| (1 <<< p6) else r5
  let r7 := if b.testBit 7 then r6 ||| (1 <<< p7) else r6
  let r8 := if b.testBit 8 then r7 ||| (1 <<< p8) else r7
  let r9 := if b.testBit 9 then r8 ||| (1 <<< p9) else r8
  let r10 := if b.testBit 10 then r9 ||| (1 <<< p10) else r9
  let r11 := if b.testBit 11 then r10 ||| (1 <<< p11) else r10
  let r12 := if b.testBit 12 then r11 ||| (1 <<< p12) else r11
  r12

def relabelRowShared (w : Nat) (row : List Nat) : List Nat :=
  let p0 := (w >>> (5*0)) &&& 31
  let p1 := (w >>> (5*1)) &&& 31
  let p2 := (w >>> (5*2)) &&& 31
  let p3 := (w >>> (5*3)) &&& 31
  let p4 := (w >>> (5*4)) &&& 31
  let p5 := (w >>> (5*5)) &&& 31
  let p6 := (w >>> (5*6)) &&& 31
  let p7 := (w >>> (5*7)) &&& 31
  let p8 := (w >>> (5*8)) &&& 31
  let p9 := (w >>> (5*9)) &&& 31
  let p10 := (w >>> (5*10)) &&& 31
  let p11 := (w >>> (5*11)) &&& 31
  let p12 := (w >>> (5*12)) &&& 31
  row.map (applyMaskPosSharedP p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12)

def isoRowSharedOK (w added : Nat) (parent child : List Nat) : Bool :=
  permMaskOK w &&
    decide (child = (relabelRowShared w (added :: parent)).insertionSort (· ≤ ·))

def scanActionSharedIso (parentTargets terminalTargets : List (List Nat)) (parent : List Nat)
    (cand targetBits a payload : Nat) : Bool :=
  if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    wfBlocks (cand :: parent) && decide (ti < targets.length) &&
      isoRowSharedOK w cand parent (targets.getD ti [])
  else scanActionSemOK parentTargets terminalTargets parent cand targetBits a payload

def consumeProf (parent : List Nat) (targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true,s)
  | si::sis, s =>
    let cand := candAt si
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    if scanActionSharedIso LFCSemD2R0.parentTargetsD2 LFCSemD2R0.terminalTargetsD2 parent cand targetBits a payload then consumeProf parent targetBits sis s2 else (false,s2)

def parent0 : List Nat := [7]
def indices0 : List Nat := legalIndicesC parent0 (costL parent0)

set_option maxHeartbeats 40000000 in
theorem prof_iso_shared :
    (consumeProf parent0 3 indices0 LFCSemD2R0.streamRow).1 = true := by
  decide +kernel

end LFCSemD2IsoSharedProf
