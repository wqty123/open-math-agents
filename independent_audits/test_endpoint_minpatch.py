# CP-SAT minimum Hamming patch distance from endpoint-cyclic split coloring.
from ortools.sat.python import cp_model
import json,collections,time
exec(open('/tmp/test_static_split_replay.py').read().split('rows=[]')[0])
def minpatch(bs,perm,tl=5):
 lines=complete_lines(bs)
 base=[]
 for A in lines:
  ps=sorted(perm[v]+1 for v in A);base.append((ps[0]+ps[-1]-1)%13)
 model=cp_model.CpModel();x=[];same=[]
 for A,b in zip(lines,base):
  ps=sorted(perm[v]+1 for v in A);mn,mx=ps[0],ps[-1]
  xx=model.NewIntVar(0,12,'x');x.append(xx)
  allowed=[c for c in range(13) if mn>c or mx<=c]
  model.AddAllowedAssignments([xx],[(c,) for c in allowed])
  z=model.NewBoolVar('same');model.Add(xx==b).OnlyEnforceIf(z);model.Add(xx!=b).OnlyEnforceIf(z.Not());same.append(z)
 for i,A in enumerate(lines):
  for j in range(i):
   if set(A).intersection(lines[j]):model.Add(x[i]!=x[j])
 model.Maximize(sum(same))
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=tl;solver.parameters.num_workers=1
 st=solver.Solve(model)
 if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
  return len(lines)-sum(solver.value(z) for z in same),st,[solver.value(xx) for xx in x],base
 return None,st,None,base
rows=[]
for line in open('/tmp/splitpkg/split_independent_witnesses.jsonl'):
 z=json.loads(line);rows.append(z)
t=time.time();out=[]
for z in rows[:30]:
 d,st,a,b=minpatch(z['blocks'],tuple(z['perm']),tl=3);out.append((z['row_index'],d,str(st)))
 print(out[-1],flush=True)
print('dist',collections.Counter(x[1] for x in out),'time',time.time()-t)
