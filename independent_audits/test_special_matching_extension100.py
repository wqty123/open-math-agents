# Test whether arbitrary edge-disjoint special near-matchings with distinct holes in K13
# automatically leave an 8-colorable remaining graph.
from ortools.sat.python import cp_model
import random
edges=[(u,v) for u in range(13) for v in range(u+1,13)];eid={e:i for i,e in enumerate(edges)}
def random_special(rng):
 # choose distinct holes then greedily build edge-disjoint near-perfect matchings
 holes=rng.sample(range(13),5);used=set();ms=[]
 for c,h in enumerate(holes):
  vs=[v for v in range(13) if v!=h];rng.shuffle(vs);m=[];covered=set()
  for u in vs:
   if u in covered:continue
   opts=[v for v in vs if v!=u and v not in covered and eid[tuple(sorted((u,v)))] not in used]
   if not opts:return None
   v=rng.choice(opts);ii=eid[tuple(sorted((u,v)))];m.append(ii);used.add(ii);covered.add(u);covered.add(v)
  if len(m)!=6:return None
  ms.append(set(m))
 return ms,used
def complement_colorable(used):
 avail=[i for i in range(78) if i not in used]
 model=cp_model.CpModel();x={i:model.NewIntVar(0,7,f'x{i}') for i in avail}
 for v in range(13):
  inc=[x[i] for i in avail if v in edges[i]]
  model.AddAllDifferent(inc)
 # symmetry break first few colors maybe not needed
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=2;solver.parameters.num_workers=1
 st=solver.Solve(model);return st in (cp_model.OPTIMAL,cp_model.FEASIBLE),st
rng=random.Random(22);stat={};cases=0;attempts=0
while cases<100 and attempts<10000:
 attempts+=1;z=random_special(rng)
 if not z:continue
 ms,used=z;cases+=1
 ok,st=complement_colorable(used);stat[(str(st),ok)]=stat.get((str(st),ok),0)+1
 
 if cases%10==0 or not ok:print(cases,ok,st,flush=True)
print('SUMMARY',stat,'cases',cases,'attempts',attempts)
