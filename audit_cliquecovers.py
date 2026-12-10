from itertools import combinations
from collections import Counter

def clique_covers(ms,cap=10000):
 n=len(ms);adj=[0]*n;edges=[]
 for i in range(n):
  for j in range(i+1,n):
   if ms[i]&ms[j]:adj[i]|=1<<j;adj[j]|=1<<i
 for i in range(n):
  for j in range(i+1,n):
   if adj[i]>>j&1:edges.append((i,j))
 eidx={e:k for k,e in enumerate(edges)};full=(1<<len(edges))-1
 cliques=[[] for _ in range(len(edges))]
 allc=[]
 for r in range(2,min(5,n)+1):
  for S in combinations(range(n),r):
   if all(adj[a]>>b&1 for a,b in combinations(S,2)):
    em=0
    for a,b in combinations(S,2):em|=1<<eidx[(min(a,b),max(a,b))]
    z=(S,em);allc.append(z)
    for a,b in combinations(S,2):cliques[eidx[(min(a,b),max(a,b))]].append(z)
 sol=[]
 def rec(cov,cur,deg):
  if len(sol)>=cap:return
  if cov==full:sol.append(cur.copy());return
  zbit=(~cov&full)&-(~cov&full);ei=zbit.bit_length()-1;a,b=edges[ei]
  for S,em in cliques[ei]:
   if not em&cov and all(deg[x]<3 for x in S):
    nd=list(deg)
    for x in S:nd[x]+=1
    rec(cov|em,cur+[S],tuple(nd))
 rec(0,[],tuple([0]*n))
 return sol

def key(x):return tuple(sorted(tuple(y) for y in x))
res=Counter();missing=[];examples=[]
for idx,l in enumerate(open('/tmp/lowaudit/exactcrit_unified_d11.txt')):
 p=l.split();ms=list(map(int,p[2:]));sol=clique_covers(ms)
 orig=[]
 for v in range(13):
  z=tuple(i for i,B in enumerate(ms) if B>>v&1)
  if len(z)>=2:orig.append(z)
 ok=key(orig) in [key(x) for x in sol]
 # filter support12/13 using support formula N+33-sumsize
 fil=[]
 supp=Counter()
 for x in sol:
  N=len(x);S=sum(len(e) for e in x);sup=N+33-S;supp[sup]+=1
  if 12<=sup<=13:fil.append(x)
 res[(len(sol),len(fil),ok)]+=1
 if not ok:missing.append(idx)
 if len(examples)<5:examples.append((idx,len(sol),len(fil),supp))
print('results(countsol,countsupport12-13,origpresent)',res,'missing',missing[:10],'examples',examples)
