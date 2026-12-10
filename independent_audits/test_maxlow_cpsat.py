# exact maximum list-edge-colored subgraph using OR-tools CP-SAT
exec(open('/tmp/greedy_lowcolor_test.py').read().split('path=sys.argv')[0])
from ortools.sat.python import cp_model
from collections import Counter
import sys

def maxlow_exact(pairs,sup,forb):
 edges=[];lists=[]
 for v,w in pairs:
  av=[c for c in range(5) if c not in forb[v] and c not in forb[w]]
  if av:edges.append((v,w));lists.append(av)
 m=cp_model.CpModel();x={}
 for ei,av in enumerate(lists):
  for c in av:x[ei,c]=m.NewBoolVar(f'x{ei}_{c}')
 for ei,av in enumerate(lists):m.Add(sum(x[ei,c] for c in av)<=1)
 for v in sup:
  for c in range(5):
   terms=[x[ei,c] for ei,(v0,w) in enumerate(edges) for cc in [c] if (v==v0 or v==w) and c in lists[ei] and (ei,c) in x]
   if terms:m.Add(sum(terms)<=1)
 m.Maximize(sum(x.values()))
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=2
 st=solver.Solve(m)
 if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):return None,[],st
 sel=[]
 for ei,e in enumerate(edges):
  if any(solver.Value(x[ei,c]) for c in lists[ei] if (ei,c) in x):sel.append(e)
 return solver.ObjectiveValue(),sel,st

def scan(path,lim):
 cnt=Counter();critdist=Counter();examples=[]
 for ms in parse(path):
  sup,pairs,pd,rep,forb=setup(ms)
  if len(sup)!=13:continue
  hi=[v for v in sup if pd[v]>=8];cls=[rep[v] for v in hi]
  if not(1 in cls and any(x>=2 for x in cls)):continue
  cnt['mixed']+=1
  if cnt['mixed']>lim:break
  obj,sel,st=maxlow_exact(pairs,sup,forb)
  if obj is None:cnt['nosol']+=1;continue
  val=evalsel(pairs,sel,sup,pd)
  cnt['demok' if val[0] else 'demfail']+=1
  cnt['forestok' if val[1] else 'forestbad']+=1
  cnt['both' if val[0] and val[1] else 'notboth']+=1
  critdist[val[2]]+=1
  if not(val[0] and val[1]) and len(examples)<3:examples.append((ms,val,dict(pd),dict(rep),{k:sorted(v) for k,v in forb.items()}))
 print(cnt,'critdist',critdist)
 print('examples',examples[:1])
scan(sys.argv[1] if len(sys.argv)>1 else '/home/ubuntu/biglines_K5_d10.txt',int(sys.argv[2]) if len(sys.argv)>2 else 100)
