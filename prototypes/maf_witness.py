import sys
sys.path.insert(0,'/home/ubuntu/attachments/3929a3b1-b806-4904-b762-f14f8cde4fdd');sys.path.insert(0,'/home/ubuntu')
from ortools.sat.python import cp_model
import check_maf

def solve_witness(blocks,time_limit=5):
 edges,nb,core=check_maf.core_edges(blocks)
 if any(i not in core for i in range(nb)):return None,'no-critical-core'
 pair_edges=[]
 for idx in core:
  e=edges[idx]
  if len(e)==2:pair_edges.append(tuple(sorted(e)))
 m=nb;chi=check_maf.large_chrom(blocks);blocksets=[set(b) for b in blocks];n=13
 pairdeg=[0]*n
 for e in pair_edges:pairdeg[e[0]]+=1;pairdeg[e[1]]+=1
 for k in range(chi,m+1):
  if k>13:break
  model=cp_model.CpModel()
  eq={(a,c):model.NewBoolVar(f'eq_{a}_{c}') for a in range(m) for c in range(k)}
  for a in range(m):model.Add(sum(eq[a,c] for c in range(k))==1)
  for a in range(m):
   for b in range(a+1,m):
    if blocksets[a]&blocksets[b]:
     for c in range(k):model.Add(eq[a,c]+eq[b,c]<=1)
  x={(ei,c):model.NewBoolVar(f'x_{ei}_{c}') for ei in range(len(pair_edges)) for c in range(k)}
  for ei in range(len(pair_edges)):model.Add(sum(x[ei,c] for c in range(k))<=1)
  inc=[[] for _ in range(n)]
  for ei,e in enumerate(pair_edges):inc[e[0]].append(ei);inc[e[1]].append(ei)
  for v in range(n):
   for c in range(k):model.Add(sum(x[ei,c] for ei in inc[v])<=1)
  for ei,e in enumerate(pair_edges):
   es=set(e)
   for a in range(m):
    if es&blocksets[a]:
     for c in range(k):model.Add(x[ei,c]+eq[a,c]<=1)
  res=[];resedge=[];sat=[]
  for v in range(n):
   rv=model.NewIntVar(0,n,f'res{v}');res.append(rv)
   model.Add(rv==pairdeg[v]-sum(x[ei,c] for ei in inc[v] for c in range(k)))
   model.Add(k+rv<=13)
   sv=model.NewBoolVar(f'sat{v}');sat.append(sv)
   model.Add(k+rv==13).OnlyEnforceIf(sv);model.Add(k+rv!=13).OnlyEnforceIf(sv.Not())
  for ei in range(len(pair_edges)):
   rb=model.NewBoolVar(f'rese{ei}');resedge.append(rb)
   model.Add(sum(x[ei,c] for c in range(k))==0).OnlyEnforceIf(rb)
   model.Add(sum(x[ei,c] for c in range(k))==1).OnlyEnforceIf(rb.Not())
  solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=time_limit;solver.parameters.num_workers=8
  iterations=0
  while iterations<100:
   iterations+=1;rc=solver.Solve(model)
   if rc not in (cp_model.OPTIMAL,cp_model.FEASIBLE):break
   S=[v for v in range(n) if solver.Value(sat[v])]
   redges=[];rei=[]
   for ei,e in enumerate(pair_edges):
    if solver.Value(resedge[ei]) and e[0] in S and e[1] in S:rei.append(ei);redges.append(e)
   cyc=check_maf.cycles_in_graph(S,redges)
   if not cyc:
    cols=[next(c for c in range(k) if solver.Value(eq[a,c])) for a in range(m)]
    matches=[]
    for c in range(k):matches.append([pair_edges[ei] for ei in range(len(pair_edges)) if solver.Value(x[ei,c])])
    wit={'k':k,'colors':cols,'matches':matches}
    ok,msg=validate_witness(blocks,wit)
    return (wit,f'k{k}-iter{iterations}-valid' if ok else 'INVALID-'+msg)
   lits=[]
   cyc_edges=[redges[ii] for ii in cyc]
   for ii in cyc:lits.append(resedge[rei[ii]].Not())
   for v in set(sum(([u,w] for u,w in cyc_edges),[])):lits.append(sat[v].Not())
   model.AddBoolOr(lits)
 return None,'no-maf-found'

def acyclic(vs,es):
 adj={v:[] for v in vs}
 for u,v in es:adj[u].append(v);adj[v].append(u)
 st={}
 def dfs(u,p):
  st[u]=1
  for v in adj[u]:
   if v==p:continue
   if st.get(v)==1:return False
   if v not in st and not dfs(v,u):return False
  st[u]=2;return True
 return all(dfs(v,-1) for v in vs if v not in st)

def validate_witness(blocks,wit):
 edges,nb,core=check_maf.core_edges(blocks)
 if any(i not in core for i in range(nb)):return False,'bad-core'
 k=wit['k'];cols=wit['colors'];matches=wit['matches']
 if len(cols)!=nb or len(matches)!=k:return False,'shape'
 bs=[set(b) for b in blocks]
 for a in range(nb):
  if not 0<=cols[a]<k:return False,'color-range'
  for b in range(a+1,nb):
   if bs[a]&bs[b] and cols[a]==cols[b]:return False,'bad-large-coloring'
 pairset=set();pd=[0]*13
 for idx in core:
  e=tuple(sorted(edges[idx]))
  if len(e)==2:pairset.add(e);pd[e[0]]+=1;pd[e[1]]+=1
 selected=set()
 for c in range(k):
  seen=[0]*13
  for e in matches[c]:
   e=tuple(sorted(e))
   if e not in pairset:return False,f'nonpair-{e}'
   if e in selected:return False,'duplicate-edge'
   selected.add(e)
   if seen[e[0]] or seen[e[1]]:return False,'not-matching'
   seen[e[0]]=seen[e[1]]=1
   for a in range(nb):
    if cols[a]==c and set(e)&bs[a]:return False,'incompatible'
 res=[]
 for v in range(13):
  inc=sum(1 for e in pairset if v in e)
  sel=sum(1 for e in selected if v in e)
  rv=inc-sel
  if rv!=pd[v]-sel:return False,'internal-count'
  if k+rv>13:return False,f'deg-{v}-{rv}'
  res.append(rv)
 sat=[v for v in range(13) if k+res[v]==13]
 red=[e for e in pairset-selected if e[0] in sat and e[1] in sat]
 if not acyclic(sat,red):return False,'cyclic'
 return True,'ok'

def parse_blocks_line(l):
 p=l.split();ms=list(map(int,p[2:]));return [[v for v in range(13) if (mask>>v)&1] for mask in ms]

def one(l):
 blocks=parse_blocks_line(l);wit,msg=solve_witness(blocks,time_limit=4)
 return msg,wit
if __name__=='__main__':
 import multiprocessing as mp,time,json
 lines=open(sys.argv[1]).read().strip().splitlines();t=time.time()
 with mp.Pool(8) as p:res=p.map(one,lines,chunksize=4)
 from collections import Counter
 print('n',len(res),'solved',sum(w is not None for m,w in res),'time',time.time()-t,Counter(m for m,w in res))
 out=[]
 for l,(m,w) in zip(lines,res):
  if w:out.append({'line':l,'witness':w})
 open(sys.argv[2],'w').write(json.dumps(out,separators=(',',':')))
 print('written',sys.argv[2],len(out))
