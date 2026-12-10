import json,itertools,sys
P=range(5)
def cost(s):return s*(s-1)//2-1
def bits(m,n):return [i for i in range(n) if m>>i&1]
def pm(m):
 x=bits(m,5);z=0
 for a,b in itertools.combinations(x,2):z|=1<<(a*5+b)
 return z
def remap(m,p):return sum(1<<p[i] for i in P if m>>i&1)
d=json.load(open('/tmp/r2h2handoff/pbd5_private_certificate.json'));bad=[]
full=sum(1<<(a*5+b) for a,b in itertools.combinations(P,2));total=0
perms=list(itertools.permutations(P))
for T in d['types']:
 ms=T['dualMasks'];cov=0
 for m in ms:
  if pm(m)&cov:bad.append(('overlap',T['type']))
  cov|=pm(m)
 if cov!=full:bad.append(('cover',T['type']))
 stab=[list(p) for p in perms if tuple(sorted(remap(m,p) for m in ms))==tuple(ms)]
 if sorted(map(tuple,stab))!=sorted(map(tuple,T['stabilizer'])):bad.append(('stab',T['type']))
 # exhaustive arithmetic completeness
 q=T['dualDegree'];rs=T['repSupport'];raw=[]
 for pv in itertools.product(range(6),repeat=5):
  ss=[q[i]+pv[i] for i in P]
  if not all(3<=s<=5 for s in ss):continue
  co=sum(cost(s) for s in ss);un=rs+sum(pv)
  if co<=23 and un<=13:raw.append((pv,co,un,ss))
 def act(pv,p):
  z=[0]*5
  for i in P:z[p[i]]=pv[i]
  return tuple(z)
 def key(pv):return min(act(pv,p) for p in stab)
 want={key(x[0]):x for x in raw}
 got={tuple(o['private']):o for o in T['privateOrbits']}
 if set(want)!=set(got):bad.append(('orbitset',T['type'],sorted(set(want)^set(got))))
 for k,o in got.items():
  pv=list(k);ss=[q[i]+pv[i] for i in P]
  if ss!=o['sizes'] or sum(cost(s) for s in ss)!=o['cost'] or rs+sum(pv)!=o['union']:bad.append(('arith',T['type'],k))
  bm=o['coreMasks']
  if len(bm)!=5 or [x.bit_count() for x in bm]!=ss:bad.append(('masksizes',o['orbitIndex']))
  for a,b in itertools.combinations(range(5),2):
   if (bm[a]&bm[b]).bit_count()!=1:bad.append(('notexactclique',o['orbitIndex'],a,b))
  union=0
  for x in bm:union|=x
  if union.bit_count()!=o['union']:bad.append(('maskunion',o['orbitIndex']))
  # compare intrinsic private counts
  priv=[0]*5
  for v in range(13):
   z=sum(1 for x in bm if x>>v&1)
   if z==1:
    for i in range(5):
     if bm[i]>>v&1:priv[i]+=1
  if priv!=pv:bad.append(('privatemismatch',o['orbitIndex'],priv,pv))
  total+=1
print('bad',bad,'types',len(d['types']),'orbits',total)
sys.exit(bool(bad))
