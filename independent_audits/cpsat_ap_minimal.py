from ortools.sat.python import cp_model
from multiprocessing import Pool

def parse(line):
 ms=list(map(int,line.split()[2:]));return [[v for v in range(13) if m>>v&1] for m in ms]
def solve(tri,tlimit=15):
 model=cp_model.CpModel();x=[model.NewIntVar(0,12,f'x{v}') for v in range(13)]
 model.AddAllDifferent(x)
 for bi,T in enumerate(tri):
  bs=[]
  for pos in range(3):
   z=T[pos];a=T[(pos+1)%3];b=T[(pos+2)%3]
   q=model.NewIntVar(-2,2,f'q{bi}_{pos}')
   sel=model.NewBoolVar(f's{bi}_{pos}')
   model.Add(x[a]+x[b]-2*x[z]==13*q).only_enforce_if(sel)
   bs.append(sel)
  model.AddBoolOr(bs)
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=tlimit
 st=solver.Solve(model)
 return solver.StatusName(st)
def job(arg):
 exi,dele,tri=arg
 sub=[T for i,T in enumerate(tri) if i!=dele]
 return exi,dele,solve(sub)
lines=['11 1fff 7 25 98 392 1568 2177 2320 577 5121 4132 2088','11 1fff 7 25 98 392 1568 2177 2320 577 5121 4132 4610','11 1fff 7 25 98 140 800 1344 2177 5152 2568 4240 2068']
jobs=[]
for exi,line in enumerate(lines):
 tri=parse(line)
 for dele in range(11):jobs.append((exi,dele,tri))
with Pool(8) as p:
 for exi,dele,st in p.imap_unordered(job,jobs):
  print(exi+1,dele,st,flush=True)
