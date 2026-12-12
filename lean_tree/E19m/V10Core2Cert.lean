import E19m.V10Term
import E19m.V10Data2
import E19m.Core2Sat
import E19m.PackedStatic2

open E19BS E19V7Stream E19V7Parse E19V10Term E19Sat E19CandMask E19PackedStatic E19AtomicMask E19Atomic

set_option maxRecDepth 100000

namespace E19V10Cert

def bsAt2 (pos : ℕ) : BS :=
  let q := pos / 2048
  let r := pos % 2048
  let st : BS := {buf:=0,bits:=0,pos:=q*2048,rest:=data10_2.drop q}
  (get st r).2

/-- Validate the fixed v10 certificate header for core2. -/
def headerResult2 : Bool × ℕ :=
  let s0 := bsAt2 0
  let (nn, s1) := get s0 32
  let (cb, s2) := get s1 8
  let (np, s3) := get s2 16
  let (ib, s4) := get s3 8
  (nn = 320 && cb = 8 && np = 33 && ib = 6, s4.pos)

/-- First independent permutation-library checkpoint. -/
def permResult2a : Bool × ℕ :=
  let r := checkPermLibFast coreMasks2 coreVerts2 permlib2 16 0 (bsAt2 64)
  (r.1, r.2.pos)

/-- Second independent permutation-library checkpoint. -/
def permResult2b : Bool × ℕ :=
  let r := checkPermLibFast coreMasks2 coreVerts2 permlib2 17 16 (bsAt2 896)
  (r.1, r.2.pos)

/-- Saturation-half validator for core2: packed permutation library, raw trie, and
candidate-wise saturation witnesses.  It intentionally stops at the terminal header. -/
def satResult2 : Bool × ℕ :=
  let st00 := bsAt2 1780
  let pr := parseLoopTP candM2 candV2 pairT2 headers2 entries2 240 8
    1000 [TravTask.node [] 0 coreCost2 coreForbid2] st00
  if !pr.1 then (false, pr.2.pos) else
  let sr := travLoopV10P candM2 candV2 pairT2 candT2 permlib2 headers2 entries2
    allMask2 m3Mask2 m4Mask2 m5Mask2 6 33 240
    1000 [TravTask.node [] 0 coreCost2 coreForbid2] pr.2
  (sr.1, sr.2.pos)

/-- Validate the terminal header independently at the saturation end position. -/
def terminalHeaderResult2 : Bool × ℕ :=
  let s0 := bsAt2 13748
  let (supn, s1) := get s0 32
  let (npi, s2) := get s1 16
  let (pbits, s3) := get s2 8
  (supn = 137 && npi = 29 && pbits = 5, s3.pos)

/-- Terminal-half validator for core2, started independently at the exact terminal
permutation-library position proved by `terminalHeader2_ok`.  This avoids deep cascade
reduction across the saturation/terminal boundary. -/
def termResult2 : Bool × ℕ :=
  let st0 := bsAt2 13804
  let (ps, st1) := parsePerms 29 st0
  let tr := termLoopT candM2 headers2 entries2 coreMasks2 ps 5 240
    1000 [TravTask.node [] 0 coreCost2 coreForbid2] st1
  (tr.1, tr.2.pos)

theorem header2_ok : headerResult2 = (true, 64) := by
  decide +kernel

theorem perm2a_ok : permResult2a = (true, 896) := by
  decide +kernel

theorem perm2b_ok : permResult2b = (true, 1780) := by
  decide +kernel

theorem sat2_ok : satResult2 = (true, 13748) := by
  decide +kernel

theorem terminalHeader2_ok : terminalHeaderResult2 = (true, 13804) := by
  decide +kernel

theorem term2_ok : termResult2 = (true, 15824) := by
  decide +kernel

end E19V10Cert

#print axioms E19V10Cert.header2_ok
#print axioms E19V10Cert.perm2a_ok
#print axioms E19V10Cert.perm2b_ok
#print axioms E19V10Cert.sat2_ok
#print axioms E19V10Cert.terminalHeader2_ok
#print axioms E19V10Cert.term2_ok
