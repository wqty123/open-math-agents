import sys,collections,time,random
from ortools.sat.python import cp_model
sys.path.insert(0,'/tmp')
from validate_factor_exact import bits,parse,core_data

def solve(blocks,pairs,time_limit=3):
 pairs=sorted(pairs);n=13;m=len(blocks);k=12;bs=[set(bits(x)) for x in blocks]
 model=cp_model.CpModel();x={(ei,c):model.NewBoolVar(f'x{ei}_{c}') for ei in range(len(pairs)) for c in range(k)}
 for ei in range(len(pairs)):model.Add(sum(x[ei,c] for c in range(k))==1)
 for c in range(k):
  for v in range(n):
   vs=[x[ei,c] for ei,e in enumerate(pairs) if v in e]
   if vs:model.Add(sum(vs)<=1)
  if c<m:
   for ei,e in enumerate(pairs):
    if e[0] in bs[c] or e[1] in bs[c]:model.Add(x[ei,c]==0)
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=time_limit;solver.parameters.num_workers=1
 st=solver.Solve(model)
 if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):return None
 return [(pairs[ei],c) for (ei,c),v in x.items() if solver.Value(v)]
if __name__=='__main__':
 lines=open('/tmp/e19full/exact5_data/biglines_K5_d11.txt').read().splitlines();random.seed(13);ix=random.sample(range(len(lines)),100)
 t=time.time();bad=[];profiles=collections.Counter()
 for i in ix:
  blocks=parse(lines[i]);cov,pairs,core=core_data(blocks);w=solve(blocks,core)
  if w is None:bad.append(i)
  else:profiles[tuple(sorted(collections.Counter(c for e,c in w).values()))]+=1
 print('ok',100-len(bad),'bad',len(bad),'time',time.time()-t,'profiles',profiles.most_common(8),bad[:5])
