import sys,collections,time,random
from ortools.sat.python import cp_model
sys.path.insert(0,'/tmp')
from validate_factor_exact import bits,parse,core_data

def solve(blocks,pairs,time_limit=3):
 pairs=sorted(pairs);n=13;k=len(blocks);bs=[set(bits(x)) for x in blocks]
 pd=[0]*n
 for u,v in pairs:pd[u]+=1;pd[v]+=1
 model=cp_model.CpModel();x={(ei,c):model.NewBoolVar(f'x{ei}_{c}') for ei in range(len(pairs)) for c in range(k)}
 for ei in range(len(pairs)):model.Add(sum(x[ei,c] for c in range(k))<=1)
 for c in range(k):
  for v in range(n):
   vs=[x[ei,c] for ei,e in enumerate(pairs) if v in e]
   if vs:model.Add(sum(vs)<=1)
  # color c forbidden on block c
  for ei,e in enumerate(pairs):
   if e[0] in bs[c] or e[1] in bs[c]:model.Add(x[ei,c]==0)
 for v in range(n):
  hit=sum(x[ei,c] for ei,e in enumerate(pairs) if v in e for c in range(k))
  model.Add(pd[v]-hit<=1)
 model.Minimize(sum(x.values()))
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=time_limit;solver.parameters.num_workers=1
 st=solver.Solve(model)
 if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):return None
 return [(pairs[ei],c) for (ei,c),v in x.items() if solver.Value(v)]
if __name__=='__main__':
 lines=open('/tmp/e19full/exact5_data/biglines_K5_d11.txt').read().splitlines();random.seed(10);ix=random.sample(range(len(lines)),100)
 t=time.time();bad=[];ec=collections.Counter()
 for i in ix:
  blocks=parse(lines[i]);cov,pairs,core=core_data(blocks);w=solve(blocks,core)
  if w is None:bad.append(i)
  else:ec[len(w)]+=1
 print('ok',100-len(bad),'bad',len(bad),'time',time.time()-t,'edges',ec,bad[:10])
