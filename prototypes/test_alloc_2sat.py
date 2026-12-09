# adaptive-allocation feasibility for residual<=8 with at most 2 saturated vertices.
# Capacity C=9 matches adaptive engine clamp C-1=8; non-exempt vertices receive one extra hit.
import sys,collections,multiprocessing as mp,time
sys.path.insert(0,'/tmp')
from test_zero_sat import parse
from ortools.sat.python import cp_model

def solve_alloc2(blocks,balanced=True,time_limit=3):
 rep=collections.Counter(sum(blocks,[]));pd=[12-2*rep[v] for v in range(13)]
 n=13;k=5;m=len(blocks);C=9;model=cp_model.CpModel();bs=[set(b) for b in blocks]
 eq={(a,c):model.NewBoolVar(f'eq{a}_{c}') for a in range(m) for c in range(k)}
 for a in range(m):model.Add(sum(eq[a,c] for c in range(k))==1)
 for a in range(m):
  for b in range(a+1,m):
   if bs[a]&bs[b]:
    for c in range(k):model.Add(eq[a,c]+eq[b,c]<=1)
 if balanced:
  for c in range(k):model.Add(sum(eq[a,c] for a in range(m))<=3)
 own={(v,c):model.NewBoolVar(f'own{v}_{c}') for v in range(n) for c in range(k)}
 y={(v,c):model.NewIntVar(0,1,f'y{v}_{c}') for v in range(n) for c in range(k)}
 exempt=[model.NewBoolVar(f'ex{v}') for v in range(n)]
 for v in range(n):
  inc=[a for a in range(m) if v in bs[a]]
  for c in range(k):
   if inc:model.AddMaxEquality(own[v,c],[eq[a,c] for a in inc])
   else:model.Add(own[v,c]==0)
   model.Add(y[v,c]+own[v,c]<=1)
 for c in range(k):model.Add(sum(y[v,c] for v in range(n))+sum(own[v,c] for v in range(n))<=C)
 for v in range(n):
  hits=sum(y[v,c] for c in range(k))
  # if not exempt: residual<=7; if exempt: only residual<=8
  model.Add(hits>=pd[v]-7).OnlyEnforceIf(exempt[v].Not())
  model.Add(hits>=pd[v]-8).OnlyEnforceIf(exempt[v])
 model.Add(sum(exempt)<=2)
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=time_limit;solver.parameters.num_workers=1
 rc=solver.Solve(model)
 if rc not in (cp_model.OPTIMAL,cp_model.FEASIBLE):return None,'nosol'
 return True,'ok'
def one(z):
 i,l=z;return i,*solve_alloc2(parse(l))
if __name__=='__main__':
 lines=open(sys.argv[1]).read().splitlines()[:int(sys.argv[2] if len(sys.argv)>2 else 100)]
 t=time.time()
 with mp.Pool(8) as p:res=p.map(one,list(enumerate(lines)),chunksize=1)
 print('n',len(res),'time',time.time()-t,collections.Counter(x[2] for x in res),'bad',[x[0] for x in res if x[2]!='ok'][:10])
