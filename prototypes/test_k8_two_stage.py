import sys,collections,time,random
from ortools.sat.python import cp_model
sys.path.insert(0,'/tmp')
from validate_factor_exact import bits,parse,core_data
from test_k8_singleton_exact_minown import solve as solve_backbone

def finish(blocks,pairs,cols,backbone,time_limit=2):
 # fixed refinement; cover r1 residual demand in paired colors 0,1,2 avoiding backbone edges
 pairs=sorted(pairs);n=13;m=len(blocks);bs=[set(bits(x)) for x in blocks]
 rep=collections.Counter(sum((bits(b) for b in blocks),[]))
 used=set(e for e,c in backbone)
 hit0=collections.Counter()
 for e,c in backbone:hit0[e[0]]+=1;hit0[e[1]]+=1
 model=cp_model.CpModel();x={(ei,c):model.NewBoolVar(f'x{ei}_{c}') for ei in range(len(pairs)) for c in range(3) if pairs[ei] not in used}
 for ei in range(len(pairs)):model.Add(sum(x.get((ei,c),0) for c in range(3))<=1)
 for c in range(3):
  for v in range(n):
   vs=[x[ei,c] for ei,e in enumerate(pairs) if v in e and (ei,c) in x]
   if vs:model.Add(sum(vs)<=1)
 sup=[set().union(*[bs[b] for b in range(m) if cols[b]==c]) for c in range(3)]
 for ei,e in enumerate(pairs):
  for c in range(3):
   if (ei,c) in x and (e[0] in sup[c] or e[1] in sup[c]):model.Add(x[ei,c]==0)
 for v in range(n):
  if rep[v]==1:
   need=6-hit0[v]
   if need>0:model.Add(sum(x[ei,c] for ei,e in enumerate(pairs) if v in e for c in range(3) if (ei,c) in x)>=need)
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=time_limit;solver.parameters.num_workers=1
 return solver.Solve(model) in (cp_model.OPTIMAL,cp_model.FEASIBLE),max((6-hit0[v] for v in range(n) if rep[v]==1),default=0)

def test_row(l,time_limit=3):
 blocks=parse(l);cov,pairs,core=core_data(blocks);w=solve_backbone(blocks,core,time_limit=time_limit)
 if not w:return 'noback'
 cols,sel=w;ok,mx=finish(blocks,core,cols,sel)
 return 'ok' if ok else 'nofinish'
if __name__=='__main__':
 lines=open('/tmp/e19full/exact5_data/biglines_K5_d11.txt').read().splitlines();random.seed(9);ix=random.sample(range(len(lines)),100)
 t=time.time();ct=collections.Counter()
 for i in ix:ct[test_row(lines[i])]+=1
 print(ct,'time',time.time()-t)
