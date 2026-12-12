import struct,sys,csv
sys.set_int_max_str_digits(2000000)
W=4096; CAND=145
# bitvector helper prefix copied from the audited scan prototype, minus unused operations retained harmlessly
pre='''set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

def addGo : List Nat → List Nat → Nat → List Nat × Nat
  | [], [], c => ([], c)
  | x :: xs, y :: ys, c =>
      let xy := Nat.xor x y
      let s := Nat.xor xy c
      let co := Nat.lor (Nat.land x y) (Nat.land c xy)
      let r := addGo xs ys co
      (s :: r.1, r.2)
  | _, _, c => ([], c)
def addBv (x y : List Nat) : List Nat := (addGo x y 0).1
def padBv (w : Nat) (x : List Nat) : List Nat := x ++ List.replicate (w - x.length) 0
def constBv (ones : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | w+1, n => (if n.testBit 0 then ones else 0) :: constBv ones w (n / 2)
def boolBv (w : Nat) (b : Nat) : List Nat := b :: List.replicate (w-1) 0
def eqGo (ones : Nat) : List Nat → List Nat → Nat → Nat
  | x :: xs, y :: ys, acc => eqGo ones xs ys (Nat.land acc (Nat.xor ones (Nat.xor x y)))
  | _, _, acc => acc
def eqBv (ones : Nat) (x y : List Nat) : Nat := eqGo ones x y ones
def ltGo (ones : Nat) : List Nat → List Nat → Nat → Nat
  | x :: xs, y :: ys, bor =>
      let xy := Nat.xor x y
      let nx := Nat.xor ones x
      let nb := Nat.lor (Nat.land nx y) (Nat.land (Nat.xor ones xy) bor)
      ltGo ones xs ys nb
  | _, _, bor => bor
def ltBv (ones : Nat) (x y : List Nat) : Nat := ltGo ones x y 0
def muxBit (ones c a b : Nat) : Nat := Nat.lor (Nat.land c a) (Nat.land (Nat.xor ones c) b)
def muxBvGo (ones c : Nat) : List Nat → List Nat → List Nat
  | a :: aa, b :: bb => muxBit ones c a b :: muxBvGo ones c aa bb
  | _, _ => []
def muxBv (ones c : Nat) (a b : List Nat) : List Nat := muxBvGo ones c a b
def maxBv (ones : Nat) (a b : List Nat) : List Nat := muxBv ones (ltBv ones a b) b a

def laneMask (planes : List Nat) (p : Nat) : Nat :=
  (List.range 13).foldl (fun acc v => acc ||| (((planes.getD v 0) >>> p) &&& 1) <<< v) 0
def laneRows (rplanes : List (List Nat)) (p : Nat) : List Nat :=
  rplanes.map fun rp => laneMask rp p
def rowsEq (a b : List Nat) : Bool :=
  a.length == b.length && (a.zip b).all fun xy => xy.1 == xy.2
def memLookupOK (rplanes : List (List Nat)) (p : Nat) (expected : List Nat) : Bool :=
  rowsEq (laneRows rplanes p) expected
def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedNat x ys
def sortNatList : List Nat → List Nat
  | [] => []
  | x :: xs => insertSortedNat x (sortNatList xs)
def pos5 (w i : Nat) : Nat := (w >>> (5*i)) % 32
def applyPosGo5 (w b : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | i :: is, acc => applyPosGo5 w b is (if b.testBit i then acc ||| (1 <<< pos5 w i) else acc)
def applyMaskPos5 (w b : Nat) : Nat := applyPosGo5 w b (List.range 13) 0
def deriveChildRows5 (perms : List Nat) (bs : List Nat) (b pid : Nat) : List Nat :=
  sortNatList ((b :: bs).map (applyMaskPos5 (perms.getD pid 0)))
def bitAt (x p : Nat) : Bool := ((x >>> p) &&& 1) == 1
def permOK5 (w : Nat) : Bool :=
  (List.range 13).all fun i => pos5 w i < 13 &&
    (List.range 13).all (fun j => i == j || pos5 w i != pos5 w j)
def popc13 (x0 : Nat) : Nat :=
  let x1 := x0 - ((x0 >>> 1) &&& 0x55555555)
  let x2 := (x1 &&& 0x33333333) + ((x1 >>> 2) &&& 0x33333333)
  let x3 := (x2 + (x2 >>> 4)) &&& 0x0f0f0f0f
  (((x3 * 0x01010101) &&& 0xffffffff) >>> 24)
def costofLocal (sz : Nat) : Nat :=
  if sz = 3 then 2 else if sz = 4 then 5 else if sz = 5 then 9 else 99
def costLLocal (bs : List Nat) : Nat := (bs.map fun u => costofLocal (popc13 u)).sum
def interBitsL (u b : Nat) : Bool := (u &&& b) != 0
def interCountBitsL (bs : List Nat) (b : Nat) : Nat :=
  (bs.map fun u => if u != b && interBitsL u b then 1 else 0).sum
def legalBitsL (bs : List Nat) (b : Nat) : Bool :=
  decide (3 ≤ popc13 b) && decide (popc13 b ≤ 5) &&
    bs.all (fun u => decide (popc13 (u &&& b) ≤ 1)) &&
    decide (costLLocal bs + costofLocal (popc13 b) ≤ 23)
def sizeDominatesBitsL (bs : List Nat) (b : Nat) : Bool :=
  bs.all fun u => decide (popc13 u ≤ popc13 b)
def tiedPassBitsL (bs : List Nat) (b : Nat) : Bool :=
  let cb := interCountBitsL bs b
  bs.all fun u =>
    if popc13 u = popc13 b then
      decide (interCountBitsL bs u + (if interBitsL u b then 1 else 0) ≤ cb)
    else true
def quickScanMaskL (bs : List Nat) (b : Nat) : Bool :=
  legalBitsL bs b && sizeDominatesBitsL bs b && tiedPassBitsL bs b
'''
def lane(vals,b):return sum(((v>>b)&1)<<r for r,v in enumerate(vals))
def band(a,b):return f'(Nat.land {a} {b})'
def bor(a,b):return f'(Nat.lor {a} {b})'
def bxor(a,b):return f'(Nat.xor {a} {b})'
def bnot(a):return f'(Nat.xor ones {a})'
def fa(a,b,c):
 xy=bxor(a,b);s=bxor(xy,c);co=bor(band(a,b),band(c,xy));return s,co
def csa_inputs(names,width=4):
 cols=[list(names)]
 while True:
  changed=False
  for w in range(len(cols)):
   while len(cols[w])>2:
    a,b,c=cols[w].pop(),cols[w].pop(),cols[w].pop()
    sm,co=fa(a,b,c)
    cols[w].append(sm)
    if w+1==len(cols):cols.append([])
    cols[w+1].append(co)
    changed=True
  if not changed:break
 return cols
def csa_add(s,prefix,names,width=4):
 cols=csa_inputs(names,width)
 for w in range(len(cols),width+1):cols.append([])
 def vec(sel):
  arr=[]
  for w in range(width):
   aa=cols[w] if w<len(cols) else []
   xx=aa[sel] if len(aa)>sel else '0'
   arr.append(xx)
  return '['+','.join(arr)+']'
 if any(len(cols[w])>2 for w in range(len(cols))):raise Exception('csa not reduced')
 s+=f'def {prefix}A : List Nat := {vec(0)}\ndef {prefix}B : List Nat := {vec(1)}\n'
 s+=f'def {prefix}V : List Nat := addBv {prefix}A {prefix}B\n'
 return s
# load batch
b=open('/tmp/scanbatch_k9pure_c145.bin','rb').read();lanes=[]
for z in range(W):
 off=16+28*z;pid=struct.unpack_from('<I',b,off)[0];rows=list(struct.unpack_from('<9H',b,off+4));lanes.append((pid,rows))
# expected decisions and base scan stats
exp=[];acceptlanes=[]
for z,(pid,rows) in enumerate(lanes):
 bad=any(bin(m&CAND).count('1')>1 for m in rows)
 ic=[sum(1 for j in range(9) if i!=j and rows[i]&rows[j]) for i in range(9)]
 inter=[bool(m&CAND) for m in rows];cc=sum(inter);mb=max(ic);hit=any(inter[i] and ic[i]==mb for i in range(9))
 passing=(cc>mb) or (cc==mb and not hit)
 legal=not bad
 acc=legal and passing;rej=legal and not passing
 exp.append((0 if legal else 1,1 if rej else 0,1 if acc else 0))
 if acc:acceptlanes.append(z)
assert len(acceptlanes)==251
s=pre+f'def ones : Nat := 0x{(1<<W)-1:x}\ndef active : Nat := ones\n'
# parent planes
for i in range(9):
 vals=[r[1][i] for r in lanes]
 for x in range(13):s+=f'def lm{i}_{x} : Nat := 0x{lane(vals,x):x}\n'
# expected output planes
for zbit,name in [(0,'expIllegal'),(1,'expReject'),(2,'expAccept')]:
 v=sum(e[zbit]<<i for i,e in enumerate(exp));s+=f'def {name} : Nat := 0x{v:x}\n'
# pair intersections and base counts
for i in range(9):
 for j in range(i+1,9):
  e=f'(Nat.land lm{i}_0 lm{j}_0)'
  for x in range(1,13):e=f'(Nat.lor {e} (Nat.land lm{i}_{x} lm{j}_{x}))'
  s+=f'def p{i}_{j} : Nat := {e}\n'
for i in range(9):
 names=[]
 for j in range(9):
  if i!=j:names.append(f'p{min(i,j)}_{max(i,j)}')
 s=csa_add(s,f'ic{i}',names,4)
# max base count
s+='def mx01 : List Nat := maxBv ones ic0V ic1V\n';cur='mx01'
for i in range(2,9):s+=f'def mx{i} : List Nat := maxBv ones {cur} ic{i}V\n';cur=f'mx{i}'
s+='def mbv : List Nat := mx8\n'
for i in range(9):s+=f'def ismax{i} : Nat := eqBv ones ic{i}V mx8\n'
# scan candidate fixed mask 145 = bits 0,4,7
for i in range(9):
 s+=f'def inter{i} : Nat := Nat.lor (Nat.lor lm{i}_0 lm{i}_4) lm{i}_7\n'
 s+=f'def ill{i} : Nat := Nat.lor (Nat.lor (Nat.land lm{i}_0 lm{i}_4) (Nat.land lm{i}_0 lm{i}_7)) (Nat.land lm{i}_4 lm{i}_7)\n'
ill='ill0'
for i in range(1,9):ill=f'(Nat.lor {ill} ill{i})'
s+=f'def illegalLines : Nat := {ill}\ndef legal : Nat := Nat.land active (Nat.xor ones illegalLines)\n'
s=csa_add(s,'cc',[f'inter{i}' for i in range(9)],4)
hits=[f'(Nat.land inter{i} ismax{i})' for i in range(9)];hit=hits[0]
for q in hits[1:]:hit=f'(Nat.lor {hit} {q})'
s+=f'def hit : Nat := {hit}\n'
s+='def gtmb : Nat := ltBv ones mbv ccV\n'
s+='def eqmb : Nat := eqBv ones ccV mbv\n'
s+='def passRaw : Nat := Nat.lor gtmb (Nat.land eqmb (Nat.xor ones hit))\n'
s+='def accept : Nat := Nat.land legal passRaw\n'
s+='def reject : Nat := Nat.land legal (Nat.xor ones passRaw)\n'
s+='def illegalOut : Nat := Nat.land active (Nat.xor ones legal)\n'
# catalog planes from scanmem_cat.bin; order exactly csv positions. pad to 256 lanes
cb=open('/tmp/scanmem_cat.bin','rb').read();n=struct.unpack_from('<I',cb,0)[0];cat=[]
for z in range(n):
 off=4+28*z;idv=struct.unpack_from('<I',cb,off)[0];rows=list(struct.unpack_from('<10H',cb,off+4));cat.append(rows)
assert n==251
CW=256
catrows=cat+[list(cat[-1]) for _ in range(CW-n)]
for i in range(10):
 vals=[r[i] for r in catrows]
 for x in range(13):s+=f'def cm{i}_{x} : Nat := 0x{lane(vals,x):x}\n'
s+='def PARENTPLANES : List (List Nat) := ['+','.join('['+','.join(f'lm{i}_{x}' for x in range(13))+']' for i in range(9))+']\n'
s+='def CATPLANES : List (List Nat) := ['+','.join('['+','.join(f'cm{i}_{x}' for x in range(13))+']' for i in range(10))+']\n'
s+='def scanReflectLane (z : Nat) : Bool := bitAt expAccept z == quickScanMaskL (laneRows PARENTPLANES z) 145\n'
# perms table sorted by first use as in csv
rows=list(csv.DictReader(open('/tmp/scanmem_lane251.csv')))
permorder=[]
for r in rows:
 p=int(r['perm5'],16) if r['perm5'].startswith('0x') else int(r['perm5'],16)
 # csv wrote hex without 0x
 if p not in permorder:permorder.append(p)
# But C++ pidx order is first use identical to csv order
s+='def PERMS : List Nat := ['+','.join(hex(x) for x in permorder)+']\n'
# edge tuple type as nested pairs: (lane,(pid,pos)); use List Nat triples flattened for simpler generated checks
# emit expected row constants and per-edge extraction checker
checks=[]
for idx,r in enumerate(rows):
 lanei=int(r['lane']);pidx=permorder.index((int(r['perm5'],16)));pos=int(r['pos']);expected=list(map(int,r['childrows'].split()))
 s+=f'def EROW{idx} : List Nat := {expected}\n'
 # derive parent rows directly from bitplanes, derive child with perm table, compare against catalog lane
 s+=f'def EDGE{idx} : Bool := bitAt expAccept {lanei} && decide ({pidx} < PERMS.length) && memLookupOK CATPLANES {pos} (deriveChildRows5 PERMS (laneRows PARENTPLANES {lanei}) {CAND} {pidx}) && rowsEq (laneRows CATPLANES {pos}) EROW{idx}\n'
 checks.append(f'EDGE{idx}')
# perm table validity and edge conjunction. Split into 4 chunks to reduce a single huge term.
chunks=[]
for ci in range(4):
 part=checks[ci::4]
 if part:
  e=part[0]
  for q in part[1:]:e=f'(and {e} {q})'
  s+=f'theorem edges_ok{ci} : ({e}) = true := by decide +kernel\n'
  chunks.append(f'edges_ok{ci}')
s+='theorem scan_planes_exact : illegalOut = expIllegal ∧ reject = expReject ∧ accept = expAccept := ⟨rfl,rfl,rfl⟩\n'
s+='theorem perms_ok : PERMS.all permOK5 = true := by decide +kernel\n'
for sr in range(16):
 s+=f'theorem scan_reflect_{sr} : ((List.range 256).map fun z => scanReflectLane (z+{sr*256})).all id = true := by decide +kernel\n'
s+='theorem scanmem_canary_compute : illegalOut = expIllegal ∧ reject = expReject ∧ accept = expAccept ∧ PERMS.all permOK5 = true := ⟨scan_planes_exact.1,scan_planes_exact.2.1,scan_planes_exact.2.2,perms_ok⟩\n'
s+='#print axioms scanmem_canary_compute\n'
s+='#print axioms scan_reflect_0\n'
s+='#print axioms scan_reflect_15\n'
for c in chunks:s+=f'#print axioms {c}\n'
open('/tmp/ScanMem4096Canary.lean','w').write(s)
print('written',len(s),'acceptlanes',len(acceptlanes),'perms',len(permorder),'cat',n)
