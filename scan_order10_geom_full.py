# Full terminal-support geometric feasibility scan for order10 factor + universal triple residual.
import networkx as nx,time,pickle,os
from itertools import combinations
from multiprocessing import Pool

def decg6(line):
 s=line.strip();n=ord(s[0])-63;bits=[]
 for ch in s[1:]:
  v=ord(ch)-63;bits += [(v>>k)&1 for k in range(5,-1,-1)]
 a=[0]*n;z=0
 for j in range(1,n):
  for i in range(j):
   if bits[z]:a[i]|=1<<j;a[j]|=1<<i
   z+=1
 return a

def comp(a):
 n=len(a);return [sum(1<<j for j in range(n) if j!=i and not (a[i]>>j)&1) for i in range(n)]

def colorings(h):
 n=len(h);out=[]
 def rec(v,col):
  if v==n:out.append(tuple(col));return
  for c in range(3):
   if all(not (h[v]>>u)&1 or col[u]!=c for u in range(v)):
    col[v]=c;rec(v+1,col)
  col[v]=-1
 rec(0,[-1]*n)
 return out

def feasible(h):
 g=comp(h);n=len(h)
 for col in colorings(h):
  edges=[];ep={}
  for i in range(n):
   for j in range(i+1,n):
    if (g[i]>>j)&1 and col[i]!=col[j]:ep[(i,j)]=len(edges);edges.append((i,j))
  full=(1<<len(edges))-1
  cliques=[]
  for mask in range(1,1<<n):
   if mask&(mask-1)==0:continue
   vs=[i for i in range(n) if mask>>i&1]
   ok=True;bm=0
   for x,y in combinations(vs,2):
    e=(min(x,y),max(x,y))
    if e not in ep:ok=False;break
    bm|=1<<ep[e]
   if ok:cliques.append((mask,bm,len(vs)-1))
  def rec(cov,inc,excess):
   if excess>11:return None
   if cov==full:
    if excess in (10,11):return []
    return None
   bo=None
   for ei,(u,v) in enumerate(edges):
    if cov>>ei&1:continue
    opts=[]
    for z,(cm,bm,ex) in enumerate(cliques):
     if (cm>>u)&1 and (cm>>v)&1 and not (bm&cov):
      ok=True
      for x in range(n):
       if (cm>>x)&1 and inc[x]>=2:ok=False;break
      if ok:opts.append(z)
    if bo is None or len(opts)<len(bo):bo=opts
    if not opts:break
   if not bo:return None
   for z in bo:
    cm,bm,ex=cliques[z];ni=list(inc)
    for x in range(n):
     if (cm>>x)&1:ni[x]+=1
    r=rec(cov|bm,ni,excess+ex)
    if r is not None:return [z]+r
   return None
  r=rec(0,[0]*n,0)
  if r is not None:
   return {'color':col,'clique_indices':r,'clique_masks':[cliques[z][0] for z in r],'edge_count':len(edges)}
 return None

def one(job):
 ix,h=job
 try:return ix,feasible(h)
 except Exception as e:return ix,{'error':repr(e)}

if __name__=='__main__':
 cat=[decg6(x) for x in open('/tmp/r2h2handoff/g10_exactcrit5_complements.graph6')]
 t=time.time()
 with Pool(8) as po:out=po.map(one,enumerate(cat),chunksize=10)
 sols={ix:s for ix,s in out if s}
 print('rows',len(cat),'feasible',len(sols),'indices',sorted(sols),'time',round(time.time()-t,2),'errors',sum('error' in s for s in sols.values()))
 pickle.dump(sols,open('/tmp/order10_geom_solutions.pkl','wb'))
