import E19m.V7Stream

open E19BS E19V7Stream E19Sat E19CandMask E19PackedStatic E19AtomicMask E19Atomic

namespace E19V10TableCheck

def verticesOfMask (b : ℕ) : List ℕ := (List.range 13).filter fun x => b.testBit x

def packVertices : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, j => (x <<< (4*j)) ||| packVertices xs (j+1)

def packedEntryOfMask (b : ℕ) : ℕ :=
  let vs := verticesOfMask b
  (vs.length <<< 20) ||| packVertices vs 0

def checkCandTablesStep (candM candV : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, b :: bs =>
    bits candM (i*13) 13 = b &&
    bits candV (i*24) 24 = packedEntryOfMask b &&
    checkCandTablesStep candM candV (i+1) bs

def checkCandTables (candM candV : ℕ) (candL : List ℕ) : Bool :=
  checkCandTablesStep candM candV 0 candL

/-- Validate that the sorted inverse table contains exactly-width entries whose mask
field agrees with `candM`, whose index is in range, and whose masks are strictly ascending. -/
def checkSortedInvStep (candM candT ncand : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, j =>
    let ent := bits candT (j*24) 24
    let mask := ent &&& 8191
    let idx := ent >>> 13
    let ok := decide (idx < ncand) && decide (bits candM (idx*13) 13 = mask)
    let sorted :=
      if j+1 < ncand then
        let nent := bits candT ((j+1)*24) 24
        decide (mask < (nent &&& 8191))
      else true
    ok && (sorted && checkSortedInvStep candM candT ncand fuel (j+1))

def checkSortedInv (candM candT ncand : ℕ) : Bool :=
  checkSortedInvStep candM candT ncand ncand 0

def forbidMaskStep (candM ncand b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel+1, i, acc =>
    let x := bits candM (i*13) 13
    let acc := if clear (b &&& x) != 0 then acc ||| (1 <<< i) else acc
    forbidMaskStep candM ncand b fuel (i+1) acc

def forbidMaskOf (candM ncand b : ℕ) : ℕ := forbidMaskStep candM ncand b ncand 0 0

def checkFtabStep (candM ftab width ncand : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, i =>
    decide (bits ftab (i*width) width = forbidMaskOf candM ncand (bits candM (i*13) 13)) &&
    checkFtabStep candM ftab width ncand fuel (i+1)

def checkFtab (candM ftab width ncand : ℕ) : Bool :=
  checkFtabStep candM ftab width ncand ncand 0

/-- Regression validation that pair-column conflict expansion agrees with the
full per-candidate conflict table on every candidate.  Production dominant-core
certificates can omit `ftab`, but small cores use this as a cross-check. -/
def checkPairTableStep (candV pairT ftab width ncand : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, i =>
    let ent := bits candV (i*24) 24
    decide (conflictMask pairT ncand ent = bits ftab (i*width) width) &&
    checkPairTableStep candV pairT ftab width ncand fuel (i+1)

def checkPairTable (candV pairT ftab width ncand : ℕ) : Bool :=
  checkPairTableStep candV pairT ftab width ncand ncand 0

def sizeMaskOfStep (candM ncand size : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel+1, i, acc =>
    let b := bits candM (i*13) 13
    sizeMaskOfStep candM ncand size fuel (i+1)
      (if popc b = size then acc ||| (1 <<< i) else acc)

def sizeMaskOf (candM ncand size : ℕ) : ℕ := sizeMaskOfStep candM ncand size ncand 0 0

def checkLegalityMasks (candM ncand allMask m3 m4 m5 : ℕ) : Bool :=
  decide (allMask = (1 <<< ncand) - 1) &&
  decide (m3 = sizeMaskOf candM ncand 3) &&
  decide (m4 = sizeMaskOf candM ncand 4) &&
  decide (m5 = sizeMaskOf candM ncand 5)

def coreForbidOf (candM ncand : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: bs => forbidMaskOf candM ncand b ||| coreForbidOf candM ncand bs

def coreCostOf : List ℕ → ℕ
  | [] => 0
  | b :: bs => costof (popc b) + coreCostOf bs

def checkCoreStatics (candM : ℕ) (core : List ℕ) (ncand coreCost coreForbid : ℕ) : Bool :=
  decide (coreCostOf core = coreCost) &&
  decide (coreForbidOf candM ncand core = coreForbid)

end E19V10TableCheck
