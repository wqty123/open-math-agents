# Terminal-support geometric scan for order9 factor + one universal residual block size s=3/4.
import networkx as nx,time,pickle
from itertools import combinations
from multiprocessing import Pool
# reuse decg6/comp/colorings style with variable colors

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

def colorings(h,nc):
 # Canonical restricted-growth color partitions; removes color-permutation duplicates.
 n=len(h);out=[]
 def rec(v,col,maxc):
  if v==n:out.append(tuple(col));return
  lim=min(nc-1,maxc+1)
  for c in range(lim+1):
   if all(not (h[v]>>u)&1 or col[u]!=c for u in range(v)):
    col[v]=c;rec(v+1,col,max(maxc,c))
  col[v]=-1
 rec(0,[-1]*n,-1)
 return out

def feasible(h,s,targets=(12,13),collect_stats=False):
 # residual size s; all 9 factor blocks triples; base support s+18
 n=len(h);g=comp(h);target_excess={s+18-t for t in targets};maxex=max(target_excess)
 stats={'nodes':0,'colorings':0,'dead':0,'excess_pruned':0}
 for col in colorings(h,s):
  stats['colorings']+=1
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
   stats['nodes']+=1
   if excess>maxex:stats['excess_pruned']+=1;return None
   if cov==full:
    if excess in target_excess:return []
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
   if not bo:stats['dead']+=1;return None
   for z in bo:
    cm,bm,ex=cliques[z];ni=list(inc)
    for x in range(n):
     if (cm>>x)&1:ni[x]+=1
    r=rec(cov|bm,ni,excess+ex)
    if r is not None:return [z]+r
   return None
  r=rec(0,[0]*n,0)
  if r is not None:
   excess=sum(bin(cliques[z][0]).count('1')-1 for z in r)
   sol={'color':col,'clique_indices':r,'clique_masks':[cliques[z][0] for z in r],'support':s+18-excess,'excess':excess}
   return (sol,stats) if collect_stats else sol
 return (None,stats) if collect_stats else None

def one(job):
 ix,h,s=job
 sol,st=feasible(h,s,collect_stats=True)
 return ix,sol,st

if __name__=='__main__':
 cat=[decg6(x) for x in open('/tmp/r2h2handoff/exactcrit_n9_r5.graph6')]
 for s in [3,4]:
  t=time.time()
  with Pool(8) as po:out=po.map(one,[(ix,h,s) for ix,h in enumerate(cat)],chunksize=5)
  sols={ix:sol for ix,sol,st in out if sol};tot={}
  for ix,sol,st in out:
   for k,v in st.items():tot[k]=tot.get(k,0)+v
  print('s',s,'rows',len(cat),'feasible',len(sols),'indices',sorted(sols),'stats',tot,'time',round(time.time()-t,2))
  pickle.dump({'solutions':sols,'stats':out},open(f'/tmp/order9_geom_s{s}_solutions.pkl','wb'))
