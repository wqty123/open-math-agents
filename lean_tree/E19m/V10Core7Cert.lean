import E19m.V10Term
import E19m.V10Data7
import E19m.Core7Sat
import E19m.PackedStatic7

open E19BS E19V7Stream E19V7Parse E19V10Term E19Sat E19CandMask E19PackedStatic E19AtomicMask E19Atomic

set_option maxRecDepth 100000

namespace E19V10Cert

def bsAt7 (pos : ℕ) : BS :=
  let q := pos / 2048
  let r := pos % 2048
  let st : BS := {buf:=0,bits:=0,pos:=q*2048,rest:=data10_7.drop q}
  (get st r).2

/-- Validate the fixed v10 certificate header for core7. -/
def headerResult7 : Bool × ℕ :=
  let s0 := bsAt7 0
  let (nn, s1) := get s0 32
  let (cb, s2) := get s1 8
  let (np, s3) := get s2 16
  let (ib, s4) := get s3 8
  (nn = 29 && cb = 7 && np = 11 && ib = 4, s4.pos)

/-- First independent permutation-library checkpoint. -/
def permResult7a : Bool × ℕ :=
  let r := checkPermLibFast coreMasks7 coreVerts7 permlib7 5 0 (bsAt7 64)
  (r.1, r.2.pos)

/-- Second independent permutation-library checkpoint. -/
def permResult7b : Bool × ℕ :=
  let r := checkPermLibFast coreMasks7 coreVerts7 permlib7 6 5 (bsAt7 324)
  (r.1, r.2.pos)

/-- Saturation-half validator for core7: packed permutation library, raw trie, and
candidate-wise saturation witnesses.  It intentionally stops at the terminal header. -/
def satResult7 : Bool × ℕ :=
  let st00 := bsAt7 636
  let pr := parseLoopTP candM7 candV7 pairT7 headers7 entries7 96 7
    300 [TravTask.node [] 0 coreCost7 coreForbid7] st00
  if !pr.1 then (false, pr.2.pos) else
  let sr := travLoopV10P candM7 candV7 pairT7 candT7 permlib7 headers7 entries7
    allMask7 m3Mask7 m4Mask7 m5Mask7 4 11 96
    300 [TravTask.node [] 0 coreCost7 coreForbid7] pr.2
  (sr.1, sr.2.pos)

/-- Validate the terminal header independently at the saturation end position. -/
def terminalHeaderResult7 : Bool × ℕ :=
  let s0 := bsAt7 1140
  let (supn, s1) := get s0 32
  let (npi, s2) := get s1 16
  let (pbits, s3) := get s2 8
  (supn = 8 && npi = 4 && pbits = 2, s3.pos)

/-- Terminal-half validator for core7, started independently at the exact terminal
permutation-library position proved by `terminalHeader7_ok`.  This avoids deep cascade
reduction across the saturation/terminal boundary. -/
def termResult7 : Bool × ℕ :=
  let st0 := bsAt7 1196
  let (ps, st1) := parsePerms 4 st0
  let tr := termLoopT candM7 headers7 entries7 coreMasks7 ps 2 96
    300 [TravTask.node [] 0 coreCost7 coreForbid7] st1
  (tr.1, tr.2.pos)

theorem header7_ok : headerResult7 = (true, 64) := by
  decide +kernel

theorem perm7a_ok : permResult7a = (true, 324) := by
  decide +kernel

theorem perm7b_ok : permResult7b = (true, 636) := by
  decide +kernel

theorem sat7_ok : satResult7 = (true, 1140) := by
  decide +kernel

theorem terminalHeader7_ok : terminalHeaderResult7 = (true, 1196) := by
  decide +kernel

theorem term7_ok : termResult7 = (true, 1360) := by
  decide +kernel

end E19V10Cert

#print axioms E19V10Cert.header7_ok
#print axioms E19V10Cert.perm7a_ok
#print axioms E19V10Cert.perm7b_ok
#print axioms E19V10Cert.sat7_ok
#print axioms E19V10Cert.terminalHeader7_ok
#print axioms E19V10Cert.term7_ok
