import sys,itertools,time,multiprocessing as mp
sys.path.insert(0,'/tmp/maflib')
from ortools.sat.python import cp_model
import check_maf
from maf_witness import validate_witness

def parse(l):return [[v for v in range(13) if int(x)>>v&1] for x in l.split()[2:]]

def solve_zero(blocks,time_limit=5,lowonly=False):
 edges,nb,core=check_maf.core_edges(blocks)
 pair_edges=[tuple(sorted(edges[i])) for i in core if len(edges[i])==2]
 all_pair_edges=list(pair_edges)
 if lowonly:
  import collections
  rep=collections.Counter(sum(blocks,[]))
  pair_edges=[e for e in pair_edges if rep[e[0]]<=2 and rep[e[1]]<=2]
 m=nb;k=5;n=13;bs=[set(b) for b in blocks]
 pd=[0]*n
 for e in all_pair_edges:pd[e[0]]+=1;pd[e[1]]+=1
 model=cp_model.CpModel();eq={(a,c):model.NewBoolVar(f'eq{a}_{c}') for a in range(m) for c in range(k)}
 for a in range(m):model.Add(sum(eq[a,c] for c in range(k))==1)
 for a in range(m):
  for b in range(a+1,m):
   if bs[a]&bs[b]:
    for c in range(k):model.Add(eq[a,c]+eq[b,c]<=1)
 x={(ei,c):model.NewBoolVar(f'x{ei}_{c}') for ei in range(len(pair_edges)) for c in range(k)}
 for ei in range(len(pair_edges)):model.Add(sum(x[ei,c] for c in range(k))<=1)
 inc=[[] for _ in range(n)]
 for ei,e in enumerate(pair_edges):inc[e[0]].append(ei);inc[e[1]].append(ei)
 for v in range(n):
  for c in range(k):model.Add(sum(x[ei,c] for ei in inc[v])<=1)
 for ei,e in enumerate(pair_edges):
  es=set(e)
  for a in range(m):
   if es&bs[a]:
    for c in range(k):model.Add(x[ei,c]+eq[a,c]<=1)
 for v in range(n):
  rv=model.NewIntVar(0,n,f'r{v}');model.Add(rv==pd[v]-sum(x[ei,c] for ei in inc[v] for c in range(k)))
  model.Add(k+rv<13)  # strict zero saturated
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=time_limit;solver.parameters.num_workers=1
 rc=solver.Solve(model)
 if rc not in (cp_model.OPTIMAL,cp_model.FEASIBLE):return None,'nosol'
 cols=[next(c for c in range(k) if solver.Value(eq[a,c])) for a in range(m)]
 matches=[[pair_edges[ei] for ei in range(len(pair_edges)) if solver.Value(x[ei,c])] for c in range(k)]
 wit={'k':k,'colors':cols,'matches':matches}
 ok,msg=validate_witness(blocks,wit)
 return wit,('ok' if ok else 'invalid-'+msg)

def one(z):
 i,l=z;w,m=solve_zero(parse(l),lowonly=True);return i,m,w
if __name__=='__main__':
 lines=open(sys.argv[1]).read().strip().splitlines()[:int(sys.argv[2] if len(sys.argv)>2 else 100)]
 t=time.time()
 with mp.Pool(8) as p:res=p.map(one,list(enumerate(lines)),chunksize=1)
 from collections import Counter
 print('n',len(res),'ok',sum(m=='ok' for i,m,w in res),'time',time.time()-t,Counter(m for i,m,w in res),'bad',[i for i,m,w in res if m!='ok'][:10])
