exec(open('/tmp/greedy_lowcolor_test.py').read().split('path=sys.argv')[0])
from ortools.sat.python import cp_model
from collections import Counter
import sys

def strong_exact(pairs,sup,pd,forb):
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
   terms=[x[ei,c] for ei,(a,b) in enumerate(edges) if (v==a or v==b) and (ei,c) in x]
   if terms:m.Add(sum(terms)<=1)
  inc=[x[ei,c] for ei,(a,b) in enumerate(edges) if (v==a or v==b) for c in lists[ei] if (ei,c) in x]
  if inc:m.Add(sum(inc)>=max(0,pd[v]-7))
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=2
 st=solver.Solve(m)
 if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):return False,[],st
 sel=[]
 for ei,e in enumerate(edges):
  if any((ei,c) in x and solver.Value(x[ei,c]) for c in lists[ei]):sel.append(e)
 return True,sel,st

def scan(path,lim):
 cnt=Counter();num=0;ex=[]
 for ms in parse(path):
  sup,pairs,pd,rep,forb=setup(ms)
  if len(sup)!=13:continue
  hi=[v for v in sup if pd[v]>=8];cls=[rep[v] for v in hi]
  if not(1 in cls and any(x>=2 for x in cls)):continue
  num+=1
  if num>lim:break
  ok,sel,st=strong_exact(pairs,sup,pd,forb)
  cnt['ok' if ok else 'fail']+=1
  if not ok and len(ex)<2:ex.append((ms,dict(pd),dict(rep),st))
 print(cnt,ex[:1])
scan(sys.argv[1] if len(sys.argv)>1 else '/home/ubuntu/biglines_K5_d11.txt',int(sys.argv[2]) if len(sys.argv)>2 else 200)
