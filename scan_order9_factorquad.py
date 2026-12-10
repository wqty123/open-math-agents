# Scan order9 + residual-triple context where the unique quad is inside the order9 factor.
import time,pickle
from itertools import combinations
from multiprocessing import Pool
exec(open('/tmp/scan_order9_geom_contexts.py').read().split("if __name__")[0])

def feasible_factorquad(h,collect_stats=False):
 # Residual triple + 8 triple factor blocks + one quad factor block.
 # Base support22; terminal support12/13 => direct excess9/10.
 n=len(h);g=comp(h);target_excess={9,10};maxex=10
 stats={'nodes':0,'colorings':0,'dead':0,'excess_pruned':0,'quad_positions':0}
 for col in colorings(h,3):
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
  for qv in range(n):
   stats['quad_positions']+=1
   cap=[3 if x==qv else 2 for x in range(n)]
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
        if (cm>>x)&1 and inc[x]>=cap[x]:ok=False;break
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
    sol={'color':col,'quadVertex':qv,'clique_indices':r,'clique_masks':[cliques[z][0] for z in r],'support':22-excess,'excess':excess}
    return (sol,stats) if collect_stats else sol
 return (None,stats) if collect_stats else None

def one(job):
 ix,h=job
 sol,st=feasible_factorquad(h,True)
 return ix,sol,st

if __name__=='__main__':
 cat=[decg6(x) for x in open('/tmp/r2h2handoff/exactcrit_n9_r5.graph6')]
 t=time.time()
 with Pool(8) as po:out=po.map(one,enumerate(cat),chunksize=3)
 sols={ix:sol for ix,sol,st in out if sol};tot={}
 for ix,sol,st in out:
  for k,v in st.items():tot[k]=tot.get(k,0)+v
 print('rows',len(cat),'feasible',len(sols),'indices',sorted(sols),'stats',tot,'time',round(time.time()-t,2))
 pickle.dump({'solutions':sols,'stats':out},open('/tmp/order9_geom_factorquad_solutions.pkl','wb'))
