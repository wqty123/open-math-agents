import json,itertools,sys
P=range(6)
def cost(s):return s*(s-1)//2-1
def bits(m):return [i for i in P if m>>i&1]
def pairs(m):
 x=bits(m);z=0
 for i,j in itertools.combinations(x,2):z|=1<<(i*6+j)
 return z
def remap(m,p):return sum(1<<p[i] for i in P if m>>i&1)
d=json.load(open('/tmp/r2h2handoff/pbd_private_certificate.json'))
bad=[]
# exact-cover validity and stabilizer validity
full=sum(1<<(i*6+j) for i,j in itertools.combinations(P,2))
for T in d['types']:
 cov=0
 for m in T['dualMasks']:
  if pairs(m)&cov:bad.append(('overlap',T['type']))
  cov|=pairs(m)
 if cov!=full:bad.append(('notcover',T['type']))
 ms=T['dualMasks']
 for p in T['stabilizer']:
  if tuple(sorted(remap(m,p) for m in ms))!=tuple(ms):bad.append(('badstab',T['type'],p))
 # arithmetic rows
 q=T['dualDegree'];rs=T['repSupport']
 for o in T['privateOrbits']:
  pv=o['private'];ss=[q[i]+pv[i] for i in P]
  if ss!=o['sizes']:bad.append(('sizes',T['type'],o))
  if sum(cost(s) for s in ss)!=o['cost']:bad.append(('cost',T['type'],o))
  if rs+sum(pv)!=o['union']:bad.append(('union',T['type'],o))
  if o['viable'] and o['cost']==22 and o['union']==10:bad.append(('badviability',T['type'],o))
# core map equations
for c in d['fixedCoreMap']:
 T=d['types'][c['type']];q=T['dualDegree'];pv=c['canonicalPrivate']
 if [q[i]+pv[i] for i in P]!=c['sizes']:bad.append(('coresize',c))
print('bad',bad,'types',len(d['types']),'viable',sum(1 for T in d['types'] for o in T['privateOrbits'] if o['viable']),'cores',len(d['fixedCoreMap']))
sys.exit(bool(bad))
