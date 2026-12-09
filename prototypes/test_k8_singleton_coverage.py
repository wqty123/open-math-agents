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
  # at most near-perfect 5 edges per singleton color
  model.Add(sum(x[ei,c] for ei in range(len(pairs)))<=5)
  for v in range(n):
   vs=[x[ei,c] for ei,e in enumerate(pairs) if v in e]
   if vs:model.Add(sum(vs)<=1)
 for ei,e in enumerate(pairs):
  for endpoint in e:
   for b in range(m):
    if endpoint in bs[b]:
     for c in range(3,8):model.Add(x[ei,c]+col[b,c]<=1)
 cov=[]
 for v in range(n):
  hit=sum(x[ei,c] for ei,e in enumerate(pairs) if v in e for c in range(3,8))
  y=model.NewIntVar(0,dem[v],f'y{v}');model.Add(y<=hit);cov.append(y)
 model.Maximize(sum(cov))
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=time_limit;solver.parameters.num_workers=1
 st=solver.Solve(model)
 if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):return None
 got=sum(solver.Value(y) for y in cov);D=sum(dem)
 return D,got,D-got,collections.Counter(dem)
if __name__=='__main__':
 lines=open('/tmp/e19full/exact5_data/biglines_K5_d11.txt').read().splitlines();random.seed(5);ix=random.sample(range(len(lines)),100)
 t=time.time();out=[]
 for i in ix:
  blocks=parse(lines[i]);cov,pairs,core=core_data(blocks);r=solve(blocks,core)
  if r:out.append((i,*r))
 print('n',len(out),'time',time.time()-t,'deficit dist',collections.Counter(x[3] for x in out),'D dist',collections.Counter(x[1] for x in out),'worst',sorted(out,key=lambda x:-x[3])[:5])
