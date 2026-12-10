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
 n=len(a);h=[0]*n
 for i in range(n):
  for j in range(i+1,n):
   if not a[i]>>j&1:h[i]|=1<<j;h[j]|=1<<i
 return h
D=json.load(open('/home/ubuntu/attachments/c6ceb297-0a57-4ba1-b4d6-effd8488a651/order10_geom_positive_witnesses.json'))
bad=[]
for w in D['feasible']:
 h=dec(w['graph6']);g=comp(h);c=w['color'];errs=[]
 # proper coloring H
 for i,j in combinations(range(10),2):
  if h[i]>>j&1 and c[i]==c[j]:errs.append('improper color')
 # direct edge set
 direct={tuple(sorted(e)) for e in combinations(range(10),2) if (g[e[0]]>>e[1]&1) and c[e[0]]!=c[e[1]]}
 covered=[];mem=[0]*10
 for m in w['directCliqueMasks']:
  vs=[x for x in range(10) if m>>x&1]
  if len(vs) not in (2,3):errs.append('bad clique size')
  if len({c[x] for x in vs})!=len(vs):errs.append('nontransverse')
  if not all(g[a]>>b&1 for a,b in combinations(vs,2)):errs.append('not G clique')
  for x in vs:mem[x]+=1
  covered += [tuple(sorted(e)) for e in combinations(vs,2)]
 if any(x>2 for x in mem):errs.append('incidence')
 if len(covered)!=len(set(covered)):errs.append('overlap')
 if set(covered)!=direct:errs.append('edge cover mismatch')
 excess=sum((m.bit_count()-1) for m in w['directCliqueMasks'])
 support=23-excess
 if excess!=w['excess'] or support!=w['support']:errs.append('arith mismatch')
 if support not in (12,13):errs.append('not terminal')
 print(w['catalogIndex'],'errors',errs,'mem',mem,'direct',len(direct),'excess',excess,'support',support)
 if errs:bad.append(w['catalogIndex'])
print('bad',bad)
