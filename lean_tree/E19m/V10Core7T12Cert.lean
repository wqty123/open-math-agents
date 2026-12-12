import E19m.V10Term
import E19m.V10Data7T12
import E19m.PackedStatic7T12

open E19BS E19V7Stream E19V7Parse E19V10Term E19Sat E19CandMask E19PackedStatic E19AtomicMask E19Atomic

set_option maxRecDepth 100000

namespace E19V10CertT

def bsAt7t12 (pos : ℕ) : BS :=
  let q := pos / 2048
  let r := pos % 2048
  let st : BS := {buf:=0,bits:=0,pos:=q*2048,rest:=data10_7t12.drop q}
  (get st r).2

def headerResult7t12 : Bool × ℕ :=
  let s0 := bsAt7t12 0
  let (nn, s1) := get s0 32
  let (cb, s2) := get s1 8
  let (np, s3) := get s2 16
  let (ib, s4) := get s3 8
  (nn = 8 && cb = 7 && np = 11 && ib = 4, s4.pos)

def permResult7t12 : Bool × ℕ :=
  let r := checkPermLibFast coreMasks7t12 coreVerts7t12 permlib7t12 11 0 (bsAt7t12 64)
  (r.1, r.2.pos)

def satResult7t12 : Bool × ℕ :=
  let st00 := bsAt7t12 636
  let pr := parseLoopTP candM7t12 candV7t12 pairT7t12 headers7t12 entries7t12 96 7
    100 [TravTask.node [] 0 coreCost7t12 coreForbid7t12] st00
  if !pr.1 then (false, pr.2.pos) else
  let sr := travLoopV10Target candM7t12 candV7t12 pairT7t12 candT7t12 permlib7t12 headers7t12 entries7t12
    allMask7t12 m3Mask7t12 m4Mask7t12 m5Mask7t12 4 11 96 12
    100 [TravTaskTS.node [] 0 coreCost7t12 coreForbid7t12 coreSup7t12] pr.2
  (sr.1, sr.2.pos)

def terminalHeaderResult7t12 : Bool × ℕ :=
  let s0 := bsAt7t12 792
  let (supn, s1) := get s0 32
  let (npi, s2) := get s1 16
  let (pbits, s3) := get s2 8
  (supn = 7 && npi = 4 && pbits = 2, s3.pos)

def termResult7t12 : Bool × ℕ :=
  let st0 := bsAt7t12 848
  let (ps, st1) := parsePerms 4 st0
  let tr := termLoopT candM7t12 headers7t12 entries7t12 coreMasks7t12 ps 2 96
    100 [TravTask.node [] 0 coreCost7t12 coreForbid7t12] st1
  (tr.1, tr.2.pos)

theorem header7t12_ok : headerResult7t12 = (true, 64) := by
  decide +kernel

theorem perm7t12_ok : permResult7t12 = (true, 636) := by
  decide +kernel

theorem sat7t12_ok : satResult7t12 = (true, 792) := by
  decide +kernel

theorem terminalHeader7t12_ok : terminalHeaderResult7t12 = (true, 848) := by
  decide +kernel

theorem term7t12_ok : termResult7t12 = (true, 1008) := by
  decide +kernel

end E19V10CertT

#print axioms E19V10CertT.header7t12_ok
#print axioms E19V10CertT.perm7t12_ok
#print axioms E19V10CertT.sat7t12_ok
#print axioms E19V10CertT.terminalHeader7t12_ok
#print axioms E19V10CertT.term7t12_ok
