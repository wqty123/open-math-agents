import json,hashlib
from itertools import combinations,permutations,product
P=range(6)
def cost(s):return s*(s-1)//2-1
def bits(m):return [i for i in P if m>>i&1]
def pairs_of(m):
 x=bits(m);z=0
 for i,j in combinations(x,2):z|=1<<(i*6+j)
 return z
subs=[]
for r in range(2,7):
 for S in combinations(P,r):
  m=sum(1<<i for i in S);subs.append((m,pairs_of(m)))
full=sum(1<<(i*6+j) for i,j in combinations(P,2))
solutions=[]
def rec(cov,cur):
 if cov==full:solutions.append(tuple(sorted(cur)));return
 bit=next(1<<(i*6+j) for i,j in combinations(P,2) if not cov&(1<<(i*6+j)))
 for m,p in subs:
  if p&bit and not p&cov:rec(cov|p,cur+[m])
rec(0,[])
def remap(m,perm):return sum(1<<perm[i] for i in P if m>>i&1)
def canon(ms):return min(tuple(sorted(remap(m,p) for m in ms)) for p in permutations(P))
classes=sorted({canon(x) for x in solutions})
classinfo=[]
all_orbits=[]
for ci,ms in enumerate(classes):
 stab=[]
 for p in permutations(P):
  if tuple(sorted(remap(m,p) for m in ms))==ms:stab.append(list(p))
 q=[sum(1 for m in ms if m>>i&1) for i in P]
 raws=[]
 for pv in product(range(6),repeat=6):
  ss=[q[i]+pv[i] for i in P]
  if any(s<3 or s>5 for s in ss):continue
  co=sum(cost(s) for s in ss);un=len(ms)+sum(pv)
  if co<=23 and un<=13:raws.append((pv,co,un,ss))
 def orbkey(pv):return min(tuple(pv[p[i]] for i in P) for p in stab)
 keys=sorted({orbkey(pv) for pv,co,un,ss in raws})
 orbrows=[]
 for key in keys:
  vals=[x for x in raws if orbkey(x[0])==key]
  pv,co,un,ss=vals[0]
  viable=not(co==22 and un==10)
  row={'private':list(pv),'sizes':ss,'cost':co,'union':un,'rawCount':len(vals),'viable':viable,'cores':[]}
  orbrows.append(row);all_orbits.append((ci,key,row))
 classinfo.append({'type':ci,'dualMasks':list(ms),'dualBlocks':[bits(m) for m in ms],'dualDegree':q,'repSupport':len(ms),'stabilizer':stab,'privateOrbits':orbrows})
# map fixed cores
coremap=[]
def orbkey_for(ci,pv):
 stab=classinfo[ci]['stabilizer']
 return min(tuple(pv[p[i]] for i in P) for p in stab)
for line in open('/tmp/proofcert/reconstructed_clique6_cores.txt'):
 p=line.split();name=p[0];ms6=list(map(int,p[2:]))
 reps=[];priv=[0]*6
 for v in range(13):
  z=sum((1<<i) for i,B in enumerate(ms6) if B>>v&1)
  if z.bit_count()>=2:reps.append(z)
  elif z:priv[z.bit_length()-1]+=1
 actual=tuple(sorted(reps));ci=None;chosen=None
 for ppp in permutations(P):
  if tuple(sorted(remap(m,ppp) for m in actual)) in classes:
   ci=classes.index(tuple(sorted(remap(m,ppp) for m in actual)));chosen=ppp;break
 if ci is None:raise Exception(('unclassified',name))
 cpriv=[0]*6
 for old in P:cpriv[chosen[old]]=priv[old]
 q=classinfo[ci]['dualDegree'];ss=[q[i]+cpriv[i] for i in P]
 found=False
 for orb in classinfo[ci]['privateOrbits']:
  if orbkey_for(ci,cpriv)==tuple(orb['private']):
   orb['cores'].append(name);found=True
 if not found:raise Exception(('orbit mismatch',name,ci,cpriv,ss))
 coremap.append({'core':name,'type':ci,'labelPermutationToCanonical':list(chosen),'canonicalPrivate':cpriv,'sizes':ss})
# validate viable orbit count and all mapped
fixedcores={}
for line in open('/tmp/proofcert/reconstructed_clique6_cores.txt'):
 p=line.split();fixedcores[p[0]]={'masks':list(map(int,p[2:])),'maskSerialization':'decimal bitmasks, bit v denotes vertex v'}
coretext='\n'.join(open('/tmp/proofcert/reconstructed_clique6_cores.txt').read().splitlines())
corehash=hashlib.sha256(open('/tmp/proofcert/reconstructed_clique6_cores.txt','rb').read()).hexdigest()
viable=sum(1 for x in all_orbits if x[2]['viable'])
mapped=sum(len(x[2]['cores']) for x in all_orbits)
out={'format':'PBD6PRIV1','bitConvention':'label bit i is 1<<i; pair bit for i<j is 1<<(6*i+j)','cost':'binom(size,2)-1','labeledExactCoverCount':len(solutions),'types':classinfo,'viableOrbitCount':viable,'fixedCoreMap':coremap,'fixedCores':fixedcores,'fixedCoreSourceSha256':corehash,'externalHypotheses':['reduced leaf large blocks have sizes 3,4,5','total cost cap is 23 with cost(binomial(size,2)-1)','support means big-block union and terminal support is at least 12','every additional large block has cost at least 2'],'counts':{'rawOrbits':len(all_orbits),'viableOrbits':viable,'mappedCores':mapped}}
open('/tmp/r2h2handoff/pbd_private_certificate.json','w').write(json.dumps(out,indent=2,sort_keys=True))
print('solutions',len(solutions),'types',len(classes),'orbits',len(all_orbits),'viable',viable,'mapped',mapped)
print([(x['core'],x['type'],x['canonicalPrivate'],x['sizes']) for x in coremap])
