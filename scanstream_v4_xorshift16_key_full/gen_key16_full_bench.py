import random,sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 1024
random.seed(3)
FULL=(1<<N)-1
M=65535
# Valid-ish worst-case synthetic rows: all 11 edge slots occupied, sizes 3/4/5.
inc=[[[0 for _ in range(N)] for j in range(11)] for v in range(13)]
sizes=[[0 for _ in range(N)] for j in range(11)]
for q in range(N):
 krow=random.randint(6,11)
 for j in range(krow):
  sz=random.choice([3,4,5]);sizes[j][q]=sz
  for v in random.sample(range(13),sz):inc[v][j][q]=1
def plane(bits):
 x=0
 for i,b in enumerate(bits):x|=b<<i
 return x
incp=[[plane(inc[v][j]) for j in range(11)] for v in range(13)]
def mx(x,c):
 y=(x+c)&M;z=y^(y>>7);w=(z+(z<<3)+31159)&M;return w^(w>>5)
lanes=[]
for q in range(N):
 card=sum(1 for j in range(11) if sizes[j][q] != 0)
 supp=len({v for v in range(13) for j in range(11) if inc[v][j][q]})
 vc=[];ec=[]
 for v in range(13):
  h=0
  for j in range(11):
   if inc[v][j][q]:
    sz=sizes[j][q]
    h += 13 if sz==3 else 145 if sz==4 else 1729
  vc.append(h&M)
 for j in range(11):ec.append(sizes[j][q])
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
 low=(card+13*supp+sum(mx(x,30731) for x in vc)+sum((mx(ec[j],39043)+3*ec[j]) for j in range(11) if sizes[j][q] != 0))&M
 lanes.append(low)
def planes(vals,bits=16):return [sum(((x>>b)&1)<<i for i,x in enumerate(vals)) for b in range(bits)]
lowp=planes(lanes)
def bitsconst(c):return '⟨'+','.join('ones' if (c>>b)&1 else '0' for b in range(16))+'⟩'
o=[]
o.append('import E19m.TerminalCompute\n')
o.append('set_option maxRecDepth 1000000\nset_option maxHeartbeats 8000000\nnamespace Key16FullBench\n')
o.append('def laneMask : Nat := (1 <<< '+str(N)+') - 1\ndef bn (x : Nat) : Nat := laneMask ^^^ x')
# structures and arithmetic
o.append('structure Bits16 where')
for b in range(16):o.append(f'  b{b} : Nat')
o.append('structure Vec4 where\n  b0 : Nat\n  b1 : Nat\n  b2 : Nat\n  b3 : Nat')
o.append('def zero4 : Vec4 := ⟨0,0,0,0⟩')
o.append('def inc4 (v : Vec4) (x : Nat) : Vec4 :=\n  let c0 := v.b0 ^^^ x\n  let carry1 := v.b0 &&& x\n  let c1 := v.b1 ^^^ carry1\n  let carry2 := v.b1 &&& carry1\n  let c2 := v.b2 ^^^ carry2\n  let carry3 := v.b2 &&& carry2\n  let c3 := v.b3 ^^^ carry3\n  ⟨c0,c1,c2,c3⟩')
o.append('def add16 (x y : Bits16) : Bits16 :=')
o.append('  let c0 := 0')
for b in range(16):
 o.append(f'  let t{b} := x.b{b} ^^^ y.b{b}')
 o.append(f'  let s{b} := t{b} ^^^ c{b}')
 o.append(f'  let c{b+1} := (x.b{b} &&& y.b{b}) ||| (c{b} &&& t{b})')
o.append('  ⟨'+','.join(f's{b}' for b in range(16))+'⟩')
o.append('def xor16 (x y : Bits16) : Bits16 := ⟨'+','.join(f'x.b{b} ^^^ y.b{b}' for b in range(16))+'⟩')
def shr(k):return '⟨'+','.join((f'x.b{b+k}' if b+k<16 else '0') for b in range(16))+'⟩'
def shl(k):return '⟨'+','.join((f'x.b{b-k}' if b>=k else '0') for b in range(16))+'⟩'
for k in [1,2,3,5,7]:
 nm=('shl' if k in [1,2,3] else 'shr')+str(k)
 # avoid collision: shl3 and shr5/7 only; explicitly write below
o.append('def shr7 (x : Bits16) : Bits16 := '+shr(7))
o.append('def shr5 (x : Bits16) : Bits16 := '+shr(5))
o.append('def shl3 (x : Bits16) : Bits16 := '+shl(3))
o.append('def shl2 (x : Bits16) : Bits16 := '+shl(2))
o.append('def shl1 (x : Bits16) : Bits16 := '+shl(1))
o.append('def mask16 (x : Bits16) (m : Nat) : Bits16 := ⟨'+','.join(f'x.b{b} &&& m' for b in range(16))+'⟩')
o.append('def cadd16 (x y : Bits16) (m : Nat) : Bits16 := add16 x (mask16 y m)')
o.append('def mx (x c cmix : Bits16) : Bits16 :=\n  let y := add16 x c\n  let z := xor16 y (shr7 y)\n  let w0 := add16 z (shl3 z)\n  let w := add16 w0 cmix\n  xor16 w (shr5 w)')
o.append('def ones : Nat := laneMask')
for nm,c in [('cv',54929),('ce',52015),('cmix',31159),('cfv',30731),('cfe',39043),('one16',1),('zero16',0)]:o.append(f'def {nm} : Bits16 := '+bitsconst(c))
# incidence planes
for v in range(13):
 for j in range(11):o.append(f'def i{v}_{j} : Nat := '+hex(incp[v][j]))
# edge counts/category and valid masks
for j in range(11):
 expr='zero4'
 for v in range(13):expr=f'inc4 ({expr}) i{v}_{j}' if v==0 else f'inc4 ({expr}) i{v}_{j}'
 o.append(f'def cnte{j} : Vec4 := '+expr)
 o.append(f'def is3e{j} : Nat := cnte{j}.b0 &&& cnte{j}.b1 &&& bn cnte{j}.b2 &&& bn cnte{j}.b3')
 o.append(f'def is4e{j} : Nat := bn cnte{j}.b0 &&& bn cnte{j}.b1 &&& cnte{j}.b2 &&& bn cnte{j}.b3')
 o.append(f'def is5e{j} : Nat := cnte{j}.b0 &&& bn cnte{j}.b1 &&& cnte{j}.b2 &&& bn cnte{j}.b3')
 o.append(f'def edgeValid{j} : Nat := '+ ' ||| '.join(f'i{v}_{j}' for v in range(13)))
# initial edge colors from counts
for j in range(11):
 o.append(f'def initE{j} : Bits16 := ⟨cnte{j}.b0,cnte{j}.b1,cnte{j}.b2,cnte{j}.b3,'+','.join(['0']*12)+'⟩')
# contributions and initial vertex colors
# constants: size3 contribution13, size4 145, size5 1729
consts=[13,145,1729]
for v in range(13):
 for j in range(11):
  o.append(f'def m3_{v}_{j} : Nat := i{v}_{j} &&& is3e{j}')
  o.append(f'def m4_{v}_{j} : Nat := i{v}_{j} &&& is4e{j}')
  o.append(f'def m5_{v}_{j} : Nat := i{v}_{j} &&& is5e{j}')
  bits=[]
  for b in range(16):
   terms=[]
   for mn,c in [('m3',13),('m4',145),('m5',1729)]:
    if (c>>b)&1:terms.append(f'{mn}_{v}_{j}')
   bits.append(' ||| '.join(terms) if terms else '0')
  o.append(f'def contrib_{v}_{j} : Bits16 := ⟨'+','.join(bits)+'⟩')
 acc='zero16'
 for j in range(11):
  o.append(f'def ivacc_{v}_{j} : Bits16 := add16 {acc} contrib_{v}_{j}')
  acc=f'ivacc_{v}_{j}'
 o.append(f'def initV{v} : Bits16 := {acc}')
# card and support counters
expr='zero4'
for j in range(11):expr=f'inc4 ({expr}) edgeValid{j}'
o.append('def cardCount : Vec4 := '+expr)
# support validity per vertex
for v in range(13):o.append(f'def vertexValid{v} : Nat := '+ ' ||| '.join(f'i{v}_{j}' for j in range(11)))
expr='zero4'
for v in range(13):expr=f'inc4 ({expr}) vertexValid{v}'
o.append('def suppCount : Vec4 := '+expr)
o.append('def card16 : Bits16 := ⟨cardCount.b0,cardCount.b1,cardCount.b2,cardCount.b3,'+','.join(['0']*12)+'⟩')
o.append('def supp16 : Bits16 := ⟨suppCount.b0,suppCount.b1,suppCount.b2,suppCount.b3,'+','.join(['0']*12)+'⟩')
o.append('def supp4 : Bits16 := shl2 supp16')
o.append('def supp8 : Bits16 := shl3 supp16')
o.append('def supp5a : Bits16 := add16 supp16 supp4')
o.append('def supp13 : Bits16 := add16 supp5a supp8')
o.append('def keyBase : Bits16 := add16 card16 supp13')
# state and step
o.append('structure WLState where')
for v in range(13):o.append(f'  v{v} : Bits16')
for j in range(11):o.append(f'  e{j} : Bits16')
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
o.append('def init : WLState := ⟨'+','.join([f'initV{v}' for v in range(13)]+[f'initE{j}' for j in range(11)])+'⟩')
o.append('def result : WLState := step (step (step (step init)))')
# aggregate low key
cur='keyBase'
for v in range(13):
 o.append(f'  '.rstrip() if False else '')
 o.append(f'def fv{v} : Bits16 := mx result.v{v} cfv cmix')
 o.append(f'def kaccv{v} : Bits16 := add16 {cur} fv{v}')
 cur=f'kaccv{v}'
for j in range(11):
 o.append(f'def fe{j} : Bits16 := mx result.e{j} cfe cmix')
 o.append(f'def threee{j} : Bits16 := add16 result.e{j} (shl1 result.e{j})')
 o.append(f'def kacce{j}a : Bits16 := cadd16 {cur} fe{j} edgeValid{j}')
 o.append(f'def kacce{j} : Bits16 := cadd16 kacce{j}a threee{j} edgeValid{j}')
 cur=f'kacce{j}'
o.append('def keylow : Bits16 := '+cur)
# expected low key planes
for b,x in enumerate(lowp):o.append(f'def xk{b} : Nat := '+hex(x))
o.append('def ok : Bool := '+ ' && '.join(f'keylow.b{b} == xk{b}' for b in range(16)))
o.append('theorem key_ok : ok = true := by\n  decide +kernel')
o.append('end Key16FullBench')
out='\n'.join(o)+'\n'
path=f'/tmp/combinedsrc/Key16FullBench{N}.lean'
open(path,'w').write(out)
print(path,'bytes',len(out),'lines',len(o))
