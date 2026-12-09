import sys,collections,time,random
from ortools.sat.python import cp_model
sys.path.insert(0,'/tmp')
from validate_factor_exact import bits,parse,core_data

def solve(blocks,pairs,time_limit=3):
 pairs=sorted(pairs);n=13;k=8;m=len(blocks);bs=[set(bits(x)) for x in blocks]
 rep=collections.Counter(sum((bits(b) for b in blocks),[]));dem=[max(0,8-2*rep[v]) for v in range(n)]
 model=cp_model.CpModel();col={(b,c):model.NewBoolVar(f'col{b}_{c}') for b in range(m) for c in range(k)}
 for b in range(m):model.Add(sum(col[b,c] for c in range(k))==1)
 for a in range(m):
  for b in range(a+1,m):
   if bs[a]&bs[b]:
    for c in range(k):model.Add(col[a,c]+col[b,c]<=1)
 for c in range(3):model.Add(sum(col[b,c] for b in range(m))==2)
 for c in range(3,8):model.Add(sum(col[b,c] for b in range(m))==1)
 x={(ei,c):model.NewBoolVar(f'x{ei}_{c}') for ei in range(len(pairs)) for c in range(3,8)}
 for ei in range(len(pairs)):model.Add(sum(x[ei,c] for c in range(3,8))<=1)
 for c in range(3,8):
  model.Add(sum(x[ei,c] for ei in range(len(pairs)))<=5)
  for v in range(n):
   vs=[x[ei,c] for ei,e in enumerate(pairs) if v in e]
   if vs:model.Add(sum(vs)<=1)
 own={(v,c):model.NewBoolVar(f'own{v}_{c}') for v in range(n) for c in range(3,8)}
 for v in range(n):
  inc=[b for b in range(m) if v in bs[b]]
  for c in range(3,8):
   if inc:model.AddMaxEquality(own[v,c],[col[b,c] for b in inc])
   else:model.Add(own[v,c]==0)
 for ei,e in enumerate(pairs):
  for endpoint in e:
   for b in range(m):
    if endpoint in bs[b]:
     for c in range(3,8):model.Add(x[ei,c]+col[b,c]<=1)
 # exact backbone: r2/r3 all demand; r1 hit in every non-owned singleton color
 for v in range(n):
  hits_by=[]
  for c in range(3,8):
   hc=sum(x[ei,c] for ei,e in enumerate(pairs) if v in e)
   hits_by.append(hc)
   if rep[v]==1:model.Add(hc+own[v,c]>=1)
  if rep[v] in (2,3):model.Add(sum(hits_by)>=dem[v])
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=time_limit;solver.parameters.num_workers=1
 return solver.Solve(model) in (cp_model.OPTIMAL,cp_model.FEASIBLE)
if __name__=='__main__':
 lines=open('/tmp/e19full/exact5_data/biglines_K5_d11.txt').read().splitlines();random.seed(6);ix=random.sample(range(len(lines)),100)
 t=time.time();bad=[]
 for i in ix:
  blocks=parse(lines[i]);cov,pairs,core=core_data(blocks)
  if not solve(blocks,core):bad.append(i)
 print('ok',100-len(bad),'bad',len(bad),'time',time.time()-t,bad[:10])
