from ortools.sat.python import cp_model
import json,collections,time,multiprocessing as mp
import itertools

def verts(m):return [v for v in range(13) if m>>v&1]
def complete_lines(bs):
 lines=[];cov=set()
 for m in bs:
  vs=tuple(sorted(verts(m)));lines.append(vs)
  for a,b in itertools.combinations(vs,2):cov.add((a,b))
 for a,b in itertools.combinations(range(13),2):
  if (a,b) not in cov:lines.append((a,b))
 return lines

def minpatch(bs,perm,tl=5):
 lines=complete_lines(bs);base=[]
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


FIXED=[tuple(range(13)),None,
(1,0,11,9,4,10,2,6,12,7,3,5,8),
(10,12,8,6,11,7,5,2,1,3,9,4,0),
(0,5,7,6,10,8,3,11,9,1,2,12,4),
(10,8,1,0,4,11,7,6,3,5,12,2,9),
(3,0,1,12,4,9,6,11,10,5,2,8,7),
(4,2,1,5,12,3,7,10,8,0,9,11,6),
(5,10,4,7,8,3,1,2,6,0,9,11,12)]
def degperm_weird(bs):
 deg=[0]*13
 for m in bs:
  for v in verts(m):deg[v]+=1
 return tuple(sorted(range(13),key=lambda v:(-deg[v],v)))
def one(z):
 bs=z['blocks'];vals=[]
 for hit in range(9):
  p=tuple(range(13)) if hit==0 else degperm_weird(bs) if hit==1 else FIXED[hit]
  d,st,a,b=minpatch(bs,p,tl=1)
  vals.append((hit,d))
 return z['row_index'],vals
rows=[]
for line in open('/tmp/splitpkg/split_independent_witnesses.jsonl'):
 z=json.loads(line);rows.append(z)
rows=rows[:100]
t=time.time();out=[]
with mp.Pool(8) as pool:
 for r in pool.imap_unordered(one,rows,chunksize=1):out.append(r)
print('time',time.time()-t)
byhit=collections.defaultdict(list);best=[]
for ix,vals in sorted(out):
 for h,d in vals:
  if d is not None:byhit[h].append(d)
 best.append(min(d for h,d in vals if d is not None))
print('hit means/maxes',[(h,round(sum(byhit[h])/len(byhit[h]),2),max(byhit[h])) for h in range(9)])
print('best dist',collections.Counter(best),'mean',sum(best)/len(best),'max',max(best))
print('examples',sorted((min(v,key=lambda x:x[1]),ix) for ix,v in out)[:10])
