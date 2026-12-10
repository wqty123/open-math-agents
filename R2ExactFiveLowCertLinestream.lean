import SplitCertificateCompute

/-!
Production-shape prototype for exact-five r2 low-color certificates.

The canonical catalog is assumed to supply the uncovered-pair endpoint layout,
the original pair-degree lanes, and the original pair adjacency grid.  This
checker therefore does not reconstruct coverage.  It validates only the large
color properness, low-color matching/avoidance through the shared accumulator,
low-degree subtraction, and the small critical forest condition.
-/

namespace R2ExactFiveLowCertLinestream

def pairTable13 : Nat :=
  55419775477589024808325112476786567278774928316953803698212150525289350989442755249405851276928462374844386994977688436337684842465856485647006234421750186555713481100360304791943655792656

def testBit (m i : Nat) : Bool := (m >>> i) % 2 = 1

def pairAt (idx : Nat) : Nat × Nat :=
  let x := (pairTable13 >>> (8 * idx)) % 256
  (x % 16, x / 16)

def lane (packed idx width : Nat) : Nat := (packed >>> (width * idx)) % (1 <<< width)

def properStep (acc m c : Nat) : Option Nat :=
  let sh := 16 * c
  let seg := (acc >>> sh) % 65536
  if (seg &&& m) = 0 then some (acc + (m <<< sh)) else none

structure LowLineState where
  acc : Nat
  lowDegrees : Nat
  lowIdx : Nat

def scanLargeGo (nblocks blocks packedLarge : Nat) (pos acc : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 =>
    if pos = nblocks then some acc
    else
      let m := (blocks >>> (16 * pos)) % 65536
      let c := lane packedLarge pos 4
      if 5 ≤ c then none
      else
        match properStep acc m c with
        | some acc' => scanLargeGo nblocks blocks packedLarge (pos+1) acc' fuel
        | none => none

def degreeAdd (degrees u v : Nat) : Nat :=
  degrees + (1 <<< (4*u)) + (1 <<< (4*v))

def scanPairsGo (npairs pairLayout lowMask packedLow : Nat) (idx : Nat) (st : LowLineState) : Nat → Option LowLineState
  | 0 => none
  | fuel+1 =>
    if idx = npairs then some st
    else
      let x := lane pairLayout idx 8
      let u := x % 16
      let v := x / 16
      if 13 ≤ u || 13 ≤ v || u = v then none
      else
        if testBit lowMask idx then
          let m := (1 <<< u) ||| (1 <<< v)
          let c := lane packedLow st.lowIdx 3
          if 5 ≤ c then none
          else
            match properStep st.acc m c with
            | some acc' =>
              scanPairsGo npairs pairLayout lowMask packedLow (idx+1)
                { acc := acc', lowDegrees := st.lowDegrees ||| m, lowIdx := st.lowIdx+1 } fuel
            | none => none
        else
          scanPairsGo npairs pairLayout lowMask packedLow (idx+1) st fuel

def scanLowEdgesGo (pairAdj nlow packedLowEdges : Nat) (idx : Nat) (st : LowLineState) : Nat → Option LowLineState
  | 0 => none
  | fuel+1 =>
    if idx = nlow then some st
    else
      let x := lane packedLowEdges idx 11
      let u := x % 16
      let v := (x / 16) % 16
      let c := x / 256
      if 13 ≤ u || 13 ≤ v || u = v || 5 ≤ c then none
      else
        if !testBit pairAdj (u + 16*v) then none
        else
          let m := (1 <<< u) ||| (1 <<< v)
          match properStep st.acc m c with
          | some acc' =>
            scanLowEdgesGo pairAdj nlow packedLowEdges (idx+1)
              { acc := acc', lowDegrees := st.lowDegrees ||| m, lowIdx := st.lowIdx+1 } fuel
          | none => none

def lane4 (packed v : Nat) : Nat := (packed >>> (4*v)) % 16

def criticalMaskGo (pairDegrees candidates bit acc : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 =>
    if bit = 13 then some acc
    else
      let pd := lane4 pairDegrees bit
      if 8 < pd then none
      else
        criticalMaskGo pairDegrees candidates (bit+1)
          (if testBit candidates bit && pd = 8 then acc + (1 <<< bit) else acc) fuel

def popcount13Go (m bit acc : Nat) : Nat → Nat
  | 0 => acc
  | fuel+1 => popcount13Go m (bit+1) (if testBit m bit then acc+1 else acc) fuel

def popcount13 (m : Nat) : Nat := popcount13Go m 0 0 13

def countCriticalEdgesGo (pairAdj crit idx acc : Nat) : Nat → Nat
  | 0 => acc
  | fuel+1 =>
    if idx = 78 then acc
    else
      let p := pairAt idx
      let gridPos := p.1 + 16 * p.2
      let both := testBit crit p.1 && testBit crit p.2
      let present := testBit pairAdj gridPos
      countCriticalEdgesGo pairAdj crit (idx+1)
        (if both && present then acc+1 else acc) fuel

def smallCriticalForestOK (pairAdj crit : Nat) : Bool :=
  let n := popcount13 crit
  if n ≤ 2 then true
  else if n = 3 then
    countCriticalEdgesGo pairAdj crit 0 0 79 ≤ 2
  else false

/-- Conditional production checker: row metadata is supplied by the canonical catalog. -/
def r2ExactFiveLowCertLineOK
    (nblocks blocks packedLarge npairs pairLayout pairDegrees pairAdj lowMask packedLow : Nat) : Bool :=
  decide ((blocks >>> (16 * nblocks)) = 0) &&
  decide ((packedLarge >>> (4 * nblocks)) = 0) &&
  decide ((pairLayout >>> (8 * npairs)) = 0) &&
  match scanLargeGo nblocks blocks packedLarge 0 0 (nblocks+1) with
  | none => false
  | some acc0 =>
    match scanPairsGo npairs pairLayout lowMask packedLow 0
        { acc := acc0, lowDegrees := 0, lowIdx := 0 } (npairs+1) with
    | none => false
    | some st =>
      decide ((lowMask >>> npairs) = 0) &&
      decide ((packedLow >>> (3 * st.lowIdx)) = 0) &&
      match criticalMaskGo pairDegrees (8191 - st.lowDegrees) 0 0 14 with
      | none => false
      | some crit => smallCriticalForestOK pairAdj crit

/-- Conditional production checker using direct 11-bit low-edge records.
Each record stores endpoint `u` in bits 0–3, endpoint `v` in bits 4–7, and
low color in bits 8–10. -/
def r2ExactFiveLowEdgesLineOK
    (nblocks blocks packedLarge pairDegrees pairAdj nlow packedLowEdges : Nat) : Bool :=
  decide ((blocks >>> (16 * nblocks)) = 0) &&
  decide ((packedLarge >>> (4 * nblocks)) = 0) &&
  match scanLargeGo nblocks blocks packedLarge 0 0 (nblocks+1) with
  | none => false
  | some acc0 =>
    match scanLowEdgesGo pairAdj nlow packedLowEdges 0
        { acc := acc0, lowDegrees := 0, lowIdx := 0 } (nlow+1) with
    | none => false
    | some st =>
      decide ((packedLowEdges >>> (11 * nlow)) = 0) &&
      match criticalMaskGo pairDegrees (8191 - st.lowDegrees) 0 0 14 with
      | none => false
      | some crit => smallCriticalForestOK pairAdj crit

/-- Even flatter production variant: the catalog directly supplies the bitmask of
vertices whose original pair degree is eight.  Since critical vertices are exactly
degree-eight vertices untouched by low edges, no degree-lane scan is needed. -/
def r2ExactFiveLowEdgesDeg8OK
    (nblocks blocks packedLarge deg8Mask pairAdj nlow packedLowEdges : Nat) : Bool :=
  decide ((blocks >>> (16 * nblocks)) = 0) &&
  decide ((packedLarge >>> (4 * nblocks)) = 0) &&
  match scanLargeGo nblocks blocks packedLarge 0 0 (nblocks+1) with
  | none => false
  | some acc0 =>
    match scanLowEdgesGo pairAdj nlow packedLowEdges 0
        { acc := acc0, lowDegrees := 0, lowIdx := 0 } (nlow+1) with
    | none => false
    | some st =>
      decide ((packedLowEdges >>> (11 * nlow)) = 0) &&
      smallCriticalForestOK pairAdj ((8191 - st.lowDegrees) &&& deg8Mask)

end R2ExactFiveLowCertLinestream
