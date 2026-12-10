import SplitCertificateCompute

/-!
Prototype direct bitstream checker for fixed-large exact-five r2 certificates.

Large blocks are packed in sixteen-bit lanes.  Large and pair colors use four-bit digits.
Pair colors are stored in completion order over the seventy-eight possible upper-triangular
pairs of `Fin 13`, skipping pairs covered internally by large blocks.  This is a kernel-cost
prototype; the list checker remains the semantic reference.
-/

namespace R2ExactFiveBitstream

def pairTable13 : Nat :=
  55419775477589024808325112476786567278774928316953803698212150525289350989442755249405851276928462374844386994977688436337684842465856485647006234421750186555713481100360304791943655792656

def upperGridMask13 : Nat :=
  25704927671551844828320456706520506679062764732658889997221888

def testBit (m i : Nat) : Bool := (m >>> i) % 2 = 1

def pairAt (idx : Nat) : Nat × Nat :=
  let x := (pairTable13 >>> (8 * idx)) % 256
  (x % 16, x / 16)

def colorDigit (packed idx : Nat) : Nat := (packed >>> (4 * idx)) % 16

def expandRowsGo (m bit acc : Nat) : Nat → Nat
  | 0 => acc
  | fuel+1 =>
    expandRowsGo m (bit+1) (if testBit m bit then acc + (1 <<< (16 * bit)) else acc) fuel

def expandRows (m : Nat) : Nat := expandRowsGo m 0 0 13

def blockPairGrid (m : Nat) : Nat :=
  ((expandRows m) * m) &&& upperGridMask13

def popcount13Go (m bit acc : Nat) : Nat → Nat
  | 0 => acc
  | fuel+1 => popcount13Go m (bit+1) (if testBit m bit then acc+1 else acc) fuel

def popcount13 (m : Nat) : Nat := popcount13Go m 0 0 13

def properStep (acc m c : Nat) : Option Nat :=
  let sh := 16 * c
  let seg := (acc >>> sh) % 65536
  if (seg &&& m) = 0 then some (acc + (m <<< sh)) else none

def addBlockPairs (m covered : Nat) : Option Nat :=
  let pg := blockPairGrid m
  if (covered &&& pg) = 0 then some (covered ||| pg) else none

structure BSState where
  acc : Nat
  covered : Nat
  pairIdx : Nat

def scanBlocksGo (nblocks blocks packedLarge : Nat) (pos : Nat) (st : BSState) : Nat → Option BSState
  | 0 => none
  | fuel+1 =>
    if pos = nblocks then some st
    else
      let m := (blocks >>> (16 * pos)) % 65536
      let pop := popcount13 m
      if 8192 ≤ m || pop < 3 || 5 < pop then none
      else
        let c := colorDigit packedLarge pos
        if 5 ≤ c then none
        else
          match properStep st.acc m c, addBlockPairs m st.covered with
          | some acc', some covered' =>
            scanBlocksGo nblocks blocks packedLarge (pos+1)
              { acc := acc', covered := covered', pairIdx := st.pairIdx } fuel
          | _, _ => none

def scanPairsGo (packedPair : Nat) (idx : Nat) (st : BSState) : Nat → Option BSState
  | 0 => none
  | fuel+1 =>
    if idx = 78 then some st
    else
      let p := pairAt idx
      let gridPos := p.1 + 16 * p.2
      if testBit st.covered gridPos then
        scanPairsGo packedPair (idx+1) st fuel
      else
        let m := (1 <<< p.1) ||| (1 <<< p.2)
        let c := colorDigit packedPair st.pairIdx
        if 13 ≤ c then none
        else
          match properStep st.acc m c with
          | some acc' =>
            scanPairsGo packedPair (idx+1)
              { acc := acc', covered := st.covered, pairIdx := st.pairIdx+1 } fuel
          | none => none

/-- Direct packed exact-five r2 certificate checker.  The shared color-class accumulator
checks large/large, pair/pair, and mixed large/pair properness in one pass. -/
def r2ExactFiveBitstreamCertificateOK
    (nblocks blocks packedLarge packedPair : Nat) : Bool :=
  decide ((blocks >>> (16 * nblocks)) = 0) &&
  decide ((packedLarge >>> (4 * nblocks)) = 0) &&
  match scanBlocksGo nblocks blocks packedLarge 0 { acc := 0, covered := 0, pairIdx := 0 } (nblocks+1) with
  | none => false
  | some st =>
    match scanPairsGo packedPair 0 st 79 with
    | none => false
    | some st' => (packedPair >>> (4 * st'.pairIdx)) = 0

end R2ExactFiveBitstream
