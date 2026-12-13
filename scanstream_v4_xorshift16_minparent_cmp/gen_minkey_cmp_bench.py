import random,sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 4096
neg=len(sys.argv)>2 and sys.argv[2]=='neg'
random.seed(4+(1 if neg else 0))
FULL=(1<<N)-1
keys=[];valid=[0]*N
# variable-length groups 1..11, first key minimum (or corrupted in negative)
groups=[]
pos=0
while pos<N:
 L=min(random.randint(1,11),N-pos)
 vals=[random.getrandbits(24) for _ in range(L)]
 vals.sort()
 if neg and L>1:vals[0],vals[-1]=vals[-1],vals[0]
 groups.append((pos,L,vals))
 for x in vals:keys.append(x)
 pos+=L
for pos,L,vals in groups:
 for d in range(1,11):
  if d<L:valid[pos+d] |= 1<<(pos)  # placeholder wrong, unused
# valid_cmp[d] bit at group start q when q+d remains in same group
valplanes=[]
for d in range(1,11):
 bits=[0]*N
 for pos,L,vals in groups:
  if d<L:bits[pos]=1
 valplanes.append(bits)
def plane(bits):
 x=0
 for i,b in enumerate(bits):x|=b<<i
 return x
kp=[[sum(((x>>b)&1)<<i for i,x in enumerate(keys))] for b in range(24)]
kp=[sum(((x>>b)&1)<<i for i,x in enumerate(keys)) for b in range(24)]
vp=[plane(x) for x in valplanes]
o=[]
o.append('import E19m.TerminalCompute\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 2000000\nnamespace MinKeyCmpBench\n')
o.append('def laneMask : Nat := (1 <<< '+str(N)+') - 1\ndef bn (x : Nat) : Nat := laneMask ^^^ x\ndef ones : Nat := laneMask')
for b,x in enumerate(kp):o.append(f'def k{b} : Nat := '+hex(x))
for i,x in enumerate(vp,1):o.append(f'def valid{i} : Nat := '+hex(x))
# compare lane q key against key at q+d. build violation expression for each distance.
vios=[]
for d in range(1,11):
 eq='ones';gt='0'
 # use nested let chains for readability
 o.append(f'def gt{d} : Nat :=')
 curgt='0';cureq='ones'
 for b in range(23,-1,-1):
  sh=f'(k{b} >>> {d})'
  o.append(f'  let nb{b} := bn {sh}')
  o.append(f'  let hb{b} := {cureq} &&& k{b} &&& nb{b}')
  o.append(f'  let ng{b} := {curgt} ||| hb{b}')
  curgt=f'ng{b}'
  o.append(f'  let df{b} := k{b} ^^^ {sh}')
  o.append(f'  let ne{b} := {cureq} &&& bn df{b}')
  cureq=f'ne{b}'
 o.append('  '+curgt)
 o.append(f'def viol{d} : Nat := valid{d} &&& gt{d}')
 vios.append(f'viol{d}')
o.append('def violations : Nat := '+ ' ||| '.join(vios))
o.append('theorem no_violations : violations = 0 := by\n  decide +kernel')
o.append('end MinKeyCmpBench')
path=f'/tmp/combinedsrc/MinKeyCmpBench{N}{"Neg" if neg else ""}.lean'
open(path,'w').write('\n'.join(o)+'\n')
print(path,len('\n'.join(o)))
