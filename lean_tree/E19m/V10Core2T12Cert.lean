import E19m.V10Term
import E19m.V10Data2T12
import E19m.PackedStatic2T12

open E19BS E19V7Stream E19V7Parse E19V10Term E19Sat E19CandMask E19PackedStatic E19AtomicMask E19Atomic

set_option maxRecDepth 100000

namespace E19V10CertT

def bsAt2t12 (pos : ℕ) : BS :=
  let q := pos / 2048
  let r := pos % 2048
  let st : BS := {buf:=0,bits:=0,pos:=q*2048,rest:=data10_2t12.drop q}
  (get st r).2

def headerResult2t12 : Bool × ℕ :=
  let s0 := bsAt2t12 0
  let (nn, s1) := get s0 32
  let (cb, s2) := get s1 8
  let (np, s3) := get s2 16
  let (ib, s4) := get s3 8
  (nn = 114 && cb = 8 && np = 33 && ib = 6, s4.pos)

def permResult2t12a : Bool × ℕ :=
  let r := checkPermLibFast coreMasks2t12 coreVerts2t12 permlib2t12 16 0 (bsAt2t12 64)
  (r.1, r.2.pos)

def permResult2t12b : Bool × ℕ :=
  let r := checkPermLibFast coreMasks2t12 coreVerts2t12 permlib2t12 17 16 (bsAt2t12 896)
  (r.1, r.2.pos)

def satResult2t12 : Bool × ℕ :=
  let st00 := bsAt2t12 1780
  let pr := parseLoopTP candM2t12 candV2t12 pairT2t12 headers2t12 entries2t12 240 8
    500 [TravTask.node [] 0 coreCost2t12 coreForbid2t12] st00
  if !pr.1 then (false, pr.2.pos) else
  let sr := travLoopV10Target candM2t12 candV2t12 pairT2t12 candT2t12 permlib2t12 headers2t12 entries2t12
    allMask2t12 m3Mask2t12 m4Mask2t12 m5Mask2t12 6 33 240 12
    500 [TravTaskTS.node [] 0 coreCost2t12 coreForbid2t12 coreSup2t12] pr.2
  (sr.1, sr.2.pos)

def terminalHeaderResult2t12 : Bool × ℕ :=
  let s0 := bsAt2t12 6680
  let (supn, s1) := get s0 32
  let (npi, s2) := get s1 16
  let (pbits, s3) := get s2 8
  (supn = 96 && npi = 29 && pbits = 5, s3.pos)

def termResult2t12 : Bool × ℕ :=
  let st0 := bsAt2t12 6736
  let (ps, st1) := parsePerms 29 st0
  let tr := termLoopT candM2t12 headers2t12 entries2t12 coreMasks2t12 ps 5 240
    500 [TravTask.node [] 0 coreCost2t12 coreForbid2t12] st1
  (tr.1, tr.2.pos)

theorem header2t12_ok : headerResult2t12 = (true, 64) := by
  decide +kernel

theorem perm2t12a_ok : permResult2t12a = (true, 896) := by
  decide +kernel

theorem perm2t12b_ok : permResult2t12b = (true, 1780) := by
  decide +kernel

theorem sat2t12_ok : satResult2t12 = (true, 6680) := by
  decide +kernel

theorem terminalHeader2t12_ok : terminalHeaderResult2t12 = (true, 6736) := by
  decide +kernel

theorem term2t12_ok : termResult2t12 = (true, 8443) := by
  decide +kernel

end E19V10CertT

#print axioms E19V10CertT.header2t12_ok
#print axioms E19V10CertT.perm2t12a_ok
#print axioms E19V10CertT.perm2t12b_ok
#print axioms E19V10CertT.sat2t12_ok
#print axioms E19V10CertT.terminalHeader2t12_ok
#print axioms E19V10CertT.term2t12_ok
