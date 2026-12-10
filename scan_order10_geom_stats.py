# Statistics/witness validation for terminal order10 geometric scan.
exec(open('/tmp/scan_order10_geom_full.py').read().split("if __name__")[0])
import pickle,time
from multiprocessing import Pool
from collections import Counter

def feasible_stats(h):
 g=comp(h);n=len(h);stats={'nodes':0,'colorings':0,'dead':0,'excess_pruned':0}
 for col in colorings(h):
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
   if excess>11:stats['excess_pruned']+=1;return None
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
   return {'color':col,'clique_indices':r,'clique_masks':[cliques[z][0] for z in r],'edge_count':len(edges)},stats
 return None,stats

def one(job):
 ix,h=job;return ix,feasible_stats(h)

def validate_witness(h,sol):
 n=len(h);g=comp(h);col=sol['color'];cms=sol['clique_masks']
 # proper coloring
 assert all(col[i]!=col[j] for i in range(n) for j in range(i+1,n) if (h[i]>>j)&1)
 ep={};edges=[]
 for i in range(n):
  for j in range(i+1,n):
   if (g[i]>>j)&1 and col[i]!=col[j]:ep[(i,j)]=len(edges);edges.append((i,j))
 cov=0;inc=[0]*n;excess=0
 for cm in cms:
  vs=[i for i in range(n) if cm>>i&1]
  assert len(vs)>=2
  bm=0
  for ii,x in enumerate(vs):
   inc[x]+=1
   for y in vs[ii+1:]:
    e=(min(x,y),max(x,y));assert e in ep and col[x]!=col[y]
    bit=1<<ep[e];assert not cov&bit;bm|=bit
  cov|=bm;excess+=len(vs)-1
 assert cov==(1<<len(edges))-1
 assert max(inc)<=2
 assert excess in (10,11)
 support=23-excess
 return {'excess':excess,'support':support,'maxinc':max(inc),'clique_sizes':sorted(bin(x).count('1') for x in cms)}

if __name__=='__main__':
 cat=[decg6(x) for x in open('/tmp/r2h2handoff/g10_exactcrit5_complements.graph6')]
 t=time.time()
 with Pool(8) as po:out=po.map(one,enumerate(cat),chunksize=10)
 sols={};tot=Counter();per=[]
 for ix,(sol,st) in out:
  for k,v in st.items():tot[k]+=v
  per.append((ix,st['nodes'],st['colorings'],bool(sol)))
  if sol:sols[ix]=(sol,validate_witness(cat[ix],sol))
 print('rows',len(cat),'feasible',len(sols),'indices',sorted(sols),'time',round(time.time()-t,2))
 print('total stats',dict(tot),'maxnodes',max(per,key=lambda x:x[1]),'node quant-ish',sorted(x[1] for x in per)[len(per)//2])
 print('witness validation')
 for ix,(sol,v) in sorted(sols.items()):print(ix,v,'color',sol['color'],'masks',sol['clique_masks'])
 pickle.dump({'solutions':sols,'stats':per,'totals':dict(tot)},open('/tmp/order10_geom_full_stats.pkl','wb'))
