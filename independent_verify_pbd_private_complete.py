# Stronger independent audit: exhaustive stabilizer and private-orbit completeness.
import json,itertools
P=range(6)
def cost(s):return s*(s-1)//2-1
def bits(m):return [i for i in P if m>>i&1]
def remap(m,p):return sum(1<<p[i] for i in P if m>>i&1)
def norm(ms):return tuple(sorted(ms))
def actpad(pv,p):
 z=[0]*6
 for i in P:z[p[i]]=pv[i]
 return tuple(z)
d=json.load(open('/tmp/r2h2handoff/pbd_private_certificate.json'))
bad=[];totraw=0
perms=list(itertools.permutations(P))
for T in d['types']:
 ms=tuple(T['dualMasks']);q=T['dualDegree'];rs=T['repSupport']
 fullstab=[list(p) for p in perms if tuple(sorted(remap(m,p) for m in ms))==norm(ms)]
 if sorted(map(tuple,fullstab))!=sorted(map(tuple,T['stabilizer'])):bad.append(('stabincomplete',T['type'],len(T['stabilizer']),len(fullstab)))
 raw=[]
 for pv in itertools.product(range(6),repeat=6):
  sizes=[q[i]+pv[i] for i in P]
  if not all(3<=s<=5 for s in sizes):continue
  co=sum(cost(s) for s in sizes);un=rs+sum(pv)
  if co<=23 and un<=13:raw.append((pv,co,un))
 totraw+=len(raw)
 orb={}
 for pv,co,un in raw:
  rep=min(actpad(pv,p) for p in fullstab)
  orb.setdefault(rep,[0,co,un])[0]+=1
 listed={tuple(o['private']):o for o in T['privateOrbits']}
 if set(listed)!=set(orb):bad.append(('orbitset',T['type'],sorted(set(orb)-set(listed)),sorted(set(listed)-set(orb))))
 for rep,o in listed.items():
  if rep in orb and (o['rawCount'],o['cost'],o['union'])!=tuple(orb[rep]):bad.append(('orbitdata',T['type'],rep,orb[rep],o))
print('bad',bad,'totalraw',totraw,'orbits',sum(len(T['privateOrbits']) for T in d['types']))
