import random,sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 1024
random.seed(6)
FULL=(1<<N)-1
inc=[[[0 for _ in range(N)] for j in range(11)] for v in range(13)]
sizes=[[0 for _ in range(N)] for j in range(11)]
for q in range(N):
 krow=random.randint(6,11)
 for j in range(krow):
  sz=random.choice([3,4,5]);sizes[j][q]=sz
  for v in random.sample(range(13),sz):inc[v][j][q]=1
# compute maximalSI candidate masks per edge slot per lane
cand=[[0 for _ in range(N)] for j in range(11)]
for q in range(N):
 k=max((sizes[j][q] for j in range(11)),default=0)
 ics=[]
 for j in range(11):
  c=0
  if sizes[j][q]:
   for m in range(11):
    if m!=j and sizes[m][q] and any(inc[v][j][q] and inc[v][m][q] for v in range(13)):c+=1
  ics.append(c)
 mxic=max((ics[j] for j in range(11) if sizes[j][q]==k),default=0)
 for j in range(11):cand[j][q]=1 if sizes[j][q]==k and ics[j]==mxic else 0
def plane(bits):
 x=0
 for i,b in enumerate(bits):x|=b<<i
 return x
incp=[[plane(inc[v][j]) for j in range(11)] for v in range(13)]
cp=[plane(cand[j]) for j in range(11)]
o=[]
o.append('import E19m.TerminalCompute\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 4000000\nnamespace MaxSIBench\n')
o.append('def laneMask : Nat := (1 <<< '+str(N)+') - 1\ndef bn (x : Nat) : Nat := laneMask ^^^ x')
o.append('structure Vec4 where\n  b0 : Nat\n  b1 : Nat\n  b2 : Nat\n  b3 : Nat')
o.append('def zero4 : Vec4 := ⟨0,0,0,0⟩')
o.append('def inc4 (v : Vec4) (x : Nat) : Vec4 :=\n  let c0 := v.b0 ^^^ x\n  let carry1 := v.b0 &&& x\n  let c1 := v.b1 ^^^ carry1\n  let carry2 := v.b1 &&& carry1\n  let c2 := v.b2 ^^^ carry2\n  let carry3 := v.b2 &&& carry2\n  let c3 := v.b3 ^^^ carry3\n  ⟨c0,c1,c2,c3⟩')
# 4bit le via gt
o.append('def gt4 (x y : Vec4) : Nat :=')
o.append('  let e3 := bn (x.b3 ^^^ y.b3)')
o.append('  let g3 := x.b3 &&& bn y.b3')
o.append('  let e2 := e3 &&& bn (x.b2 ^^^ y.b2)')
o.append('  let g2 := e3 &&& x.b2 &&& bn y.b2')
o.append('  let e1 := e2 &&& bn (x.b1 ^^^ y.b1)')
o.append('  let g1 := e2 &&& x.b1 &&& bn y.b1')
o.append('  let g0 := e1 &&& x.b0 &&& bn y.b0')
o.append('  g3 ||| g2 ||| g1 ||| g0')
o.append('def le4 (x y : Vec4) : Nat := bn (gt4 x y)')
# input incidence
for v in range(13):
 for j in range(11):o.append(f'def i{v}_{j} : Nat := '+hex(incp[v][j]))
# cardinality and valid/size classes
for j in range(11):
 expr='zero4'
 for v in range(13):expr=f'inc4 ({expr}) i{v}_{j}'
 o.append(f'def cnte{j} : Vec4 := '+expr)
 o.append(f'def is3e{j} : Nat := cnte{j}.b0 &&& cnte{j}.b1 &&& bn cnte{j}.b2 &&& bn cnte{j}.b3')
 o.append(f'def is4e{j} : Nat := bn cnte{j}.b0 &&& bn cnte{j}.b1 &&& cnte{j}.b2 &&& bn cnte{j}.b3')
 o.append(f'def is5e{j} : Nat := cnte{j}.b0 &&& bn cnte{j}.b1 &&& cnte{j}.b2 &&& bn cnte{j}.b3')
 o.append(f'def valid{j} : Nat := '+ ' ||| '.join(f'i{v}_{j}' for v in range(13)))
# maximum size class lanes
for z in [3,4,5]:
 o.append(f'def has{z} : Nat := '+ ' ||| '.join(f'(valid{j} &&& is{z}e{j})' for j in range(11)))
o.append('def maxis5 : Nat := has5')
o.append('def maxis4 : Nat := bn has5 &&& has4')
o.append('def maxis3 : Nat := bn has5 &&& bn has4')
for j in range(11):
 o.append(f'def sizecand{j} : Nat := valid{j} &&& ((is5e{j} &&& maxis5) ||| (is4e{j} &&& maxis4) ||| (is3e{j} &&& maxis3))')
# pairwise intersections and interCount
for j in range(11):
 for k in range(11):
  if j!=k:
   terms=[]
   for v in range(13):terms.append(f'(i{v}_{j} &&& i{v}_{k})')
   o.append(f'def inter{j}_{k} : Nat := '+ ' ||| '.join(terms))
for j in range(11):
 expr='zero4'
 for k in range(11):
  if j!=k:expr=f'inc4 ({expr}) inter{j}_{k}'
 o.append(f'def ic{j} : Vec4 := '+expr)
# maximal candidates: all size candidates have ic <= ic_j
for j in range(11):
 parts=[]
 for k in range(11):
  parts.append(f'(bn sizecand{k} ||| le4 ic{k} ic{j})')
 o.append(f'def cand{j} : Nat := sizecand{j} &&& '+ ' &&& '.join(parts))
# expected candidate planes
for j in range(11):o.append(f'def xc{j} : Nat := '+hex(cp[j]))
o.append('def ok : Bool := '+ ' && '.join(f'cand{j} == xc{j}' for j in range(11)))
o.append('theorem maxsi_ok : ok = true := by\n  decide +kernel')
o.append('end MaxSIBench')
path=f'/tmp/combinedsrc/MaxSIBench{N}.lean'
open(path,'w').write('\n'.join(o)+'\n')
print(path,len('\n'.join(o)))
