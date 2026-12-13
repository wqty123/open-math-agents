import random,sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 1024
random.seed(2)
FULL=(1<<N)-1
# random independent incidence bits density .3 for each vertex-edge pair, lane-varying
inc=[[[1 if random.random()<.3 else 0 for _ in range(N)] for j in range(11)] for v in range(13)]
def plane(bits):
 x=0
 for i,b in enumerate(bits):x|=b<<i
 return x
incp=[[plane(inc[v][j]) for j in range(11)] for v in range(13)]
# initial scalar colors constant across lanes
iv=[(456+1237*v)%65536 for v in range(13)]
ie=[(789+3451*j)%65536 for j in range(11)]
M=65535
def mx(x,c):
 y=(x+c)&M;z=y^(y>>7);w=(z+(z<<3)+31159)&M;return w^(w>>5)
def step(vc,ec):
 nv=[]
 for v in range(13):
  mes=[mx(ec[j],54929) for j in range(11)]
  h=vc[v]
  for j in range(11):
   # lane independent simulation handled outside; scalar helper unused
   pass
  nv.append(h)
# lane-accurate python simulation
def sim():
 lanes=[]
 for q in range(N):
  vc=iv[:];ec=ie[:]
  for r in range(4):
   mes=[mx(x,54929) for x in ec]
   mvs=[mx(x,52015) for x in vc]
   nv=[]
   for v in range(13):
    h=vc[v]
    for j in range(11):
     if inc[v][j][q]:h=(h+mes[j])&M
    nv.append(h)
   ne=[]
   for j in range(11):
    h=ec[j]
    for v in range(13):
     if inc[v][j][q]:h=(h+mvs[v])&M
    ne.append(h)
   vc,ec=nv,ne
  lanes.append((vc,ec))
 return lanes
lanes=sim()
def planes(vals,bits=16):return [sum(((x>>b)&1)<<i for i,x in enumerate(vals)) for b in range(bits)]
def bitsconst(c):return '⟨'+','.join('ones' if (c>>b)&1 else '0' for b in range(16))+'⟩'
def bitstruct(vals):return '⟨'+','.join(str(x) for x in vals)+'⟩'
o=[]
o.append('import E19m.TerminalCompute\n')
o.append('set_option maxRecDepth 1000000\nnamespace WL16Bench\n')
o.append('structure Bits16 where')
for b in range(16):o.append(f'  b{b} : Nat')
o.append('def add16 (x y : Bits16) : Bits16 :=')
o.append('  let c0 := 0')
for b in range(16):
 o.append(f'  let t{b} := x.b{b} ^^^ y.b{b}')
 o.append(f'  let s{b} := t{b} ^^^ c{b}')
 o.append(f'  let c{b+1} := (x.b{b} &&& y.b{b}) ||| (c{b} &&& t{b})')
o.append('  ⟨'+','.join(f's{b}' for b in range(16))+'⟩')
o.append('def xor16 (x y : Bits16) : Bits16 := ⟨'+','.join(f'x.b{b} ^^^ y.b{b}' for b in range(16))+'⟩')
o.append('def and16 (x y : Bits16) : Bits16 := ⟨'+','.join(f'x.b{b} &&& y.b{b}' for b in range(16))+'⟩')
def shr(k):return '⟨'+','.join((f'x.b{b+k}' if b+k<16 else '0') for b in range(16))+'⟩'
def shl(k):return '⟨'+','.join((f'x.b{b-k}' if b>=k else '0') for b in range(16))+'⟩'
o.append('def shr7 (x : Bits16) : Bits16 := '+shr(7))
o.append('def shr5 (x : Bits16) : Bits16 := '+shr(5))
o.append('def shl3 (x : Bits16) : Bits16 := '+shl(3))
o.append('def mask16 (x : Bits16) (m : Nat) : Bits16 := ⟨'+','.join(f'x.b{b} &&& m' for b in range(16))+'⟩')
o.append('def cadd16 (x y : Bits16) (m : Nat) : Bits16 := add16 x (mask16 y m)')
o.append('def mx (x c cmix : Bits16) : Bits16 :=')
o.append('  let y := add16 x c')
o.append('  let z := xor16 y (shr7 y)')
o.append('  let w0 := add16 z (shl3 z)')
o.append('  let w := add16 w0 cmix')
o.append('  xor16 w (shr5 w)')
o.append('def ones : Nat := '+hex(FULL))
o.append('def cv : Bits16 := '+bitsconst(54929))
o.append('def ce : Bits16 := '+bitsconst(52015))
o.append('def cmix : Bits16 := '+bitsconst(31159))
# incidence plane defs
for v in range(13):
 for j in range(11):o.append(f'def i{v}_{j} : Nat := '+hex(incp[v][j]))
# state structure
o.append('structure WLState where')
for v in range(13):o.append(f'  v{v} : Bits16')
for j in range(11):o.append(f'  e{j} : Bits16')
# step function
o.append('def step (st : WLState) : WLState :=')
for j in range(11):o.append(f'  let me{j} := mx st.e{j} cv cmix')
for v in range(13):o.append(f'  let mv{v} := mx st.v{v} ce cmix')
for v in range(13):
 cur=f'st.v{v}'
 for j in range(11):
  nm=f'xv{v}_{j}'
  o.append(f'  let {nm} := cadd16 {cur} me{j} i{v}_{j}')
  cur=nm
 o.append(f'  let nv{v} := {cur}')
for j in range(11):
 cur=f'st.e{j}'
 for v in range(13):
  nm=f'xe{j}_{v}'
  o.append(f'  let {nm} := cadd16 {cur} mv{v} i{v}_{j}')
  cur=nm
 o.append(f'  let ne{j} := {cur}')
o.append('  ⟨'+','.join([f'nv{v}' for v in range(13)]+[f'ne{j}' for j in range(11)])+'⟩')
# initial state constants all lanes
o.append('def init : WLState := ⟨'+','.join([bitsconst(x) for x in iv+ie])+'⟩')
o.append('def result : WLState := step (step (step (step init)))')
# expected final planes
allvals=[]
for name,idx in [(f'v{v}',v) for v in range(13)]+[(f'e{j}',j) for j in range(11)]:
 vals=[lanes[q][0][idx] if name.startswith('v') else lanes[q][1][idx] for q in range(N)]
 ps=planes(vals)
 for b,x in enumerate(ps):o.append(f'def x{name}_{b} : Nat := '+hex(x))
checks=[]
for name in [f'v{v}' for v in range(13)]+[f'e{j}' for j in range(11)]:
 for b in range(16):checks.append(f'result.{name}.b{b} == x{name}_{b}')
o.append('def ok : Bool := '+ ' && '.join(checks))
o.append('theorem wl_ok : ok = true := by\n  decide +kernel')
o.append('end WL16Bench')
out='\n'.join(o)+'\n'
path=f'/tmp/combinedsrc/WL16Bench{N}.lean'
open(path,'w').write(out)
print(path,'bytes',len(out),'lines',len(o))
