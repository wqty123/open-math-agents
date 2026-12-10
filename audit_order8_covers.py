from itertools import combinations
# H=C5 on vertices0..4 plus isolated5,6,7; G=dense complement=C5joinK3 orientation
n=8
h=[0]*n
for i in range(5):h[i]|=1<<((i-1)%5)|1<<((i+1)%5)
g=[0]*n
for i in range(n):
 for j in range(n):
  if i!=j and not(h[i]>>j&1):g[i]|=1<<j
# cliques sizes2..5 in G
cliques=[]
for z in range(2,6):
 for vs in combinations(range(n),z):
  if all(g[a]>>b&1 for ii,a in enumerate(vs) for b in vs[ii+1:]):
   m=sum(1<<x for x in vs);cliques.append((m,vs))
edges=[(i,j) for i in range(n) for j in range(i+1,n) if g[i]>>j&1]
print('G edges',len(edges),'cliques',len(cliques),'bysize',{z:sum(1 for m,v in cliques if len(v)==z) for z in range(2,6)})
# enumerate exact edge covers. choose first uncovered edge.
def exact_covers(cap):
 out=[]
 def rec(cov,inc,cur):
  if cov==(1<<len(edges))-1:
   out.append(tuple(sorted(cur)));return
  ei=next(i for i in range(len(edges)) if not cov>>i&1)
  a,b=edges[ei]
  for ci,(m,vs) in enumerate(cliques):
   if not(a in vs and b in vs):continue
   if any(inc[v]>=cap[v] for v in vs):continue
   mm=0;ok=True
   for ii,x in enumerate(vs):
    for y in vs[ii+1:]:
     k=edges.index((min(x,y),max(x,y)))
     if cov>>k&1:ok=False;break
     mm|=1<<k
    if not ok:break
   if not ok:continue
   inc2=inc[:]
   for v in vs:inc2[v]+=1
   rec(cov|mm,inc2,cur+[ci])
 rec(0,[0]*n,[])
 return out
base=[3]*8
assignments={'all3':[base]}
for name,k,size in [('one4',1,4),('two4',2,4),('one5',1,5)]:
 arr=[]
 for hi in combinations(range(n),k):
  cap=[3]*8
  for v in hi:cap[v]=size
  arr.append(cap)
 assignments[name]=arr
for name,capslist in assignments.items():
 total=0;supp={};qdist={}
 for cap in capslist:
  cov=exact_covers(cap);total+=len(cov)
  for c in cov:
   qdist[len(c)]=qdist.get(len(c),0)+1
   pt=0;blocks=[0]*n
   for ci in c:
    m,vs=cliques[ci]
    for v in vs:blocks[v]|=1<<pt
    pt+=1
   for v in range(n):
    while blocks[v].bit_count()<cap[v]:blocks[v]|=1<<pt;pt+=1
   supp[pt]=supp.get(pt,0)+1
 print(name,'covers_all_positions',total,'qdist',qdist,'supportdist',supp)
