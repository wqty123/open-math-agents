import json
from itertools import combinations

def dec(s):
 n=ord(s[0])-63;a=[0]*n;z=0
 for j in range(1,n):
  for i in range(j):
   if (ord(s[1+z//6])-63)>>(5-z%6)&1:a[i]|=1<<j;a[j]|=1<<i
   z+=1
 return a
def comp(a):
 n=len(a);g=[0]*n
 for i,j in combinations(range(n),2):
  if not a[i]>>j&1:g[i]|=1<<j;g[j]|=1<<i
 return g
D=json.load(open('/home/ubuntu/attachments/f9d63264-ab90-4524-984f-d217ccc7827b/order9_geom_positive_witnesses.json'))
spec={
 'allTripleResidualTriple':dict(s=3,base=21,quad=False),
 'factorQuadResidualTriple':dict(s=3,base=22,quad=True),
 # infer key below
}
for lname,layer in D['layers'].items():
 if lname=='allTripleResidualTriple':s=3;base=21;needquad=False
 elif lname=='factorQuadResidualTriple':s=3;base=22;needquad=True
 elif lname=='residualQuad':s=4;base=22;needquad=False
 else:
  print('unknown layer',lname);continue
 bad=[];sizes=set();supports=set();qv=set()
 for w in layer['witnesses']:
  h=dec(w['graph6']);g=comp(h);c=w['color'];errs=[]
  if len(c)!=9 or any(x<0 or x>=s for x in c):errs.append('bad color range')
  for i,j in combinations(range(9),2):
   if h[i]>>j&1 and c[i]==c[j]:errs.append('improper color')
  direct={tuple(sorted(e)) for e in combinations(range(9),2) if (g[e[0]]>>e[1]&1) and c[e[0]]!=c[e[1]]}
  covered=[];mem=[0]*9
  for m in w['directCliqueMasks']:
   vs=[x for x in range(9) if m>>x&1];sizes.add(len(vs))
   if not (2<=len(vs)<=s):errs.append('bad clique size')
   if len({c[x] for x in vs})!=len(vs):errs.append('nontransverse')
   if not all(g[a]>>b&1 for a,b in combinations(vs,2)):errs.append('not G clique')
   for x in vs:mem[x]+=1
   covered += [tuple(sorted(e)) for e in combinations(vs,2)]
  quad=w.get('quadVertex')
  if needquad and quad is None:errs.append('missing quad')
  if not needquad and quad is not None:errs.append('unexpected quad')
  caps=[3 if x==quad else 2 for x in range(9)] if needquad else [2]*9
  if any(mem[x]>caps[x] for x in range(9)):errs.append('cap violation')
  if len(covered)!=len(set(covered)):errs.append('overlap')
  if set(covered)!=direct:errs.append('edge mismatch')
  excess=sum(m.bit_count()-1 for m in w['directCliqueMasks'])
  support=base-excess
  supports.add(support)
  if excess!=w['excess'] or support!=w['support']:errs.append('arith mismatch')
  if support not in (12,13):errs.append('not terminal')
  if errs:bad.append((w['catalogIndex'],errs))
  qv.add(quad)
 print(lname,'count',len(layer['witnesses']),'bad',len(bad),'sizes',sorted(sizes),'supports',sorted(supports),'quadvertices',sorted(x for x in qv if x is not None)[:20])
 if bad[:3]:print(' examples',bad[:3])
