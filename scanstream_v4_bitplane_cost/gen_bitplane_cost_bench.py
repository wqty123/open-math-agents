import struct
# reconstruct type0 rows for first 4097 scan states, as in intersection canary
path='/tmp/e19scanprod/sicm0001_edges_v1.bin';data=open(path,'rb').read();ne=(len(data)-96)//24;NS=5000
par=[0]*NS;cand=[0]*NS
for z in range(ne):
 q=96+z*24;p,c=struct.unpack_from('<II',data,q);a=struct.unpack_from('<H',data,q+8)[0];typ=data[q+10]
 if typ==0 and c<NS:par[c]=p;cand[c]=a
rows=[[] for _ in range(NS)]
for i in range(1,NS):rows[i]=sorted(rows[par[i]]+[cand[i]])
def costof(n):return 2 if n==3 else 5 if n==4 else 9
cost=[0]*NS
for i in range(1,NS):cost[i]=cost[par[i]]+costof(cand[i].bit_count())
W=4096;states=list(range(1,W+1));full=(1<<W)-1
def mkplane(pred):
 x=0
 for l,s in enumerate(states):
  if pred(s,l):x|=1<<l
 return x
# candidate vertex planes + parent cost bitplanes (5 bits little endian)
planes=[]
for v in range(13):planes.append((f'c{v}',mkplane(lambda s,l,v=v:(cand[s]>>v)&1)))
for b in range(5):planes.append((f'pc{b}',mkplane(lambda s,l,b=b:(cost[par[s]]>>b)&1)))
# optional negative corruption controlled by file rewriting after generation
out=['import E19m.TerminalCompute\n\nnamespace BitplaneCostBench\nset_option maxRecDepth 1000000\n\n']
for name,x in planes:out.append(f'def {name} : Nat := 0x{x:x}\n')
out.append('''
def laneMask : Nat := (1 <<< 4096) - 1
def bn (x : Nat) : Nat := laneMask ^^^ x

structure Vec4 where b0 b1 b2 b3 : Nat
structure Vec5 where b0 b1 b2 b3 b4 : Nat

def zero4 : Vec4 := ⟨0,0,0,0⟩

def inc4 (v : Vec4) (x : Nat) : Vec4 :=
  let c0 := v.b0 ^^^ x
  let carry1 := v.b0 &&& x
  let c1 := v.b1 ^^^ carry1
  let carry2 := v.b1 &&& carry1
  let c2 := v.b2 ^^^ carry2
  let carry3 := v.b2 &&& carry2
  let c3 := v.b3 ^^^ carry3
  ⟨c0,c1,c2,c3⟩

def candCount : Vec4 :=
  inc4 (inc4 (inc4 (inc4 (inc4 (inc4 (inc4 (inc4 (inc4 (inc4 (inc4 (inc4 (inc4 zero4 c0) c1) c2) c3) c4) c5) c6) c7) c8) c9) c10) c11) c12

def eq3v (v : Vec4) : Nat := v.b0 &&& v.b1 &&& bn v.b2 &&& bn v.b3
def eq4v (v : Vec4) : Nat := bn v.b0 &&& bn v.b1 &&& v.b2 &&& bn v.b3
def eq5v (v : Vec4) : Nat := v.b0 &&& bn v.b1 &&& v.b2 &&& bn v.b3

def size3 : Nat := eq3v candCount
def size4 : Nat := eq4v candCount
def size5 : Nat := eq5v candCount
def validSize : Nat := size3 ||| size4 ||| size5
def sizeViolations : Nat := bn validSize

def cc0 : Nat := size4 ||| size5
def cc1 : Nat := size3
def cc2 : Nat := size4
def cc3 : Nat := size5
def cc4 : Nat := 0

def add5pc : Vec5 :=
  let s0 := pc0 ^^^ cc0
  let carry1 := (pc0 &&& cc0)
  let x1 := pc1 ^^^ cc1
  let s1 := x1 ^^^ carry1
  let carry2 := (pc1 &&& cc1) ||| (carry1 &&& x1)
  let x2 := pc2 ^^^ cc2
  let s2 := x2 ^^^ carry2
  let carry3 := (pc2 &&& cc2) ||| (carry2 &&& x2)
  let x3 := pc3 ^^^ cc3
  let s3 := x3 ^^^ carry3
  let carry4 := (pc3 &&& cc3) ||| (carry3 &&& x3)
  let x4 := pc4 ^^^ cc4
  let s4 := x4 ^^^ carry4
  ⟨s0,s1,s2,s3,s4⟩

-- parent cost is at most 21 and candidate cost at most 9, so the 5-bit sum is exact.
-- Values 24..31 are exactly those with bits 4 and 3 both set.
def costViolations : Nat := add5pc.b4 &&& add5pc.b3
def violations : Nat := sizeViolations ||| costViolations

set_option maxHeartbeats 2000000 in
theorem no_violations : violations = 0 := by
  decide +kernel

end BitplaneCostBench
''')
open('/tmp/BitplaneCost4096Bench.lean','w').write(''.join(out))
print('written',sum(map(len,out)),'costmax',max(cost[par[s]] for s in states),'cand sizes',sorted({cand[s].bit_count() for s in states}))
