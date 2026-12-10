import json,hashlib
from itertools import combinations,permutations,product
N=5;P=range(N)
def cost(s):return s*(s-1)//2-1
def bits(m):return [i for i in P if m>>i&1]
def pairmask(m):
 x=bits(m);z=0
 for a,b in combinations(x,2):z|=1<<(a*N+b)
 return z
subs=[]
for r in range(2,N+1):
 for S in combinations(P,r):
  m=sum(1<<i for i in S);subs.append((m,pairmask(m)))
full=sum(1<<(a*N+b) for a,b in combinations(P,2));solutions=[]
def rec(cov,cur):
 if cov==full:solutions.append(tuple(sorted(cur)));return
 bit=next(1<<(a*N+b) for a,b in combinations(P,2) if not cov&(1<<(a*N+b)))
 for m,p in subs:
  if p&bit and not p&cov:rec(cov|p,cur+[m])
rec(0,[])
def remap(m,p):return sum(1<<p[i] for i in P if m>>i&1)
def canon(ms):return min(tuple(sorted(remap(m,p) for m in ms)) for p in permutations(P))
types=sorted({canon(x) for x in solutions})
allor=[];typeout=[]
for ti,ms in enumerate(types):
 stab=[list(p) for p in permutations(P) if tuple(sorted(remap(m,p) for m in ms))==ms]
 q=[sum(1 for m in ms if m>>i&1) for i in P];rs=len(ms)
 raw=[]
 for pv in product(range(6),repeat=N):
  ss=[q[i]+pv[i] for i in P]
  if any(s<3 or s>5 for s in ss):continue
  co=sum(cost(s) for s in ss);un=rs+sum(pv)
  if co<=23 and un<=13:raw.append((pv,co,un,ss))
 def key(pv):return min(tuple(pv[p[i]] for i in P) for p in stab)
 keys=sorted({key(x[0]) for x in raw})
 orbs=[]
 for k in keys:
  vals=[x for x in raw if key(x[0])==k]
  pv,co,un,ss=vals[0]
  # canonical 13-vertex realization: first one vertex per dual replication block, then private vertices
  vertex=0;bmasks=[0]*N;dualvertices=[]
  for dm in ms:
   for i in bits(dm):bmasks[i]|=1<<vertex
   dualvertices.append({'vertex':vertex,'dualMask':dm,'labels':bits(dm)});vertex+=1
  for i in P:
   for _ in range(pv[i]):bmasks[i]|=1<<vertex;vertex+=1
  if vertex!=un:raise Exception(('union mismatch',vertex,un))
  idx=len(allor)
  row={'orbitIndex':idx,'private':list(pv),'sizes':ss,'cost':co,'union':un,'rawCount':len(vals),'coreMasks':bmasks,'realizationVertexCount':vertex}
  orbs.append(row);allor.append((ti,row))
 typeout.append({'type':ti,'dualMasks':list(ms),'dualBlocks':[bits(m) for m in ms],'dualDegree':q,'repSupport':rs,'stabilizer':stab,'privateOrbits':orbs})
out={'format':'PBD5PRIV1','bitConvention':'dual label bit i is 1<<i; realization vertex bit v is 1<<v','cost':'binom(size,2)-1','labeledExactCoverCount':len(solutions),'types':typeout,'counts':{'exactCoverTypes':len(types),'rawOrbits':len(allor)},'externalHypotheses':['large block sizes are 3,4,5','cost cap 23 with cost(binomial(size,2)-1)','core realization universe has 13 vertices']}
txt=json.dumps(out,indent=2,sort_keys=True)
open('/tmp/r2h2handoff/pbd5_private_certificate.json','w').write(txt)
with open('/tmp/r2h2handoff/pbd5_anchor_reps.txt','w') as f:
 for ti,o in allor:
  f.write(f"anchor{o['orbitIndex']} type{ti} cost{o['cost']} union{o['union']} sizes{'_'.join(map(str,o['sizes']))} masks {' '.join(map(str,o['coreMasks']))}\n")
print('solutions',len(solutions),'types',len(types),'orbits',len(allor),'jsonbytes',len(txt),'sha',hashlib.sha256(txt.encode()).hexdigest())
