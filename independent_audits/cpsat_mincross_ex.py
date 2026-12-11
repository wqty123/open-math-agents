from ortools.sat.python import cp_model
import sys,time
rows=[[[0,1,2],[0,3,4],[1,5,6],[3,7,8],[5,9,10],[0,7,11],[4,8,11],[0,6,9],[0,10,12],[2,5,12],[3,5,11]],[[0,1,2],[0,3,4],[1,5,6],[3,7,8],[5,9,10],[0,7,11],[4,8,11],[0,6,9],[0,10,12],[2,5,12],[1,9,12]],[[0,1,2],[0,3,4],[1,5,6],[2,3,7],[5,8,9],[6,8,10],[0,7,11],[5,10,12],[3,9,11],[4,7,12],[2,4,11]]]

def solve(tri,limit=600):
 model=cp_model.CpModel();x=[model.NewIntVar(0,12,f'x{v}') for v in range(13)]
 model.AddAllDifferent(x)
 crossvars=[]
 cov=[set() for _ in range(13)]
 for T in tri:
  for a in T:
   for b in T:
    if a!=b:cov[a].add(b)
 for bi,T in enumerate(tri):
  choices=[];cv=[]
  # loop midpoint z
  for z in T:
   a,b=[u for u in T if u!=z]
   sel=model.NewBoolVar(f'l{bi}_{z}')
   q=model.NewIntVar(-2,2,f'ql{bi}_{z}')
   model.Add(x[a]+x[b]-2*x[z]==13*q).only_enforce_if(sel)
   choices.append(sel);cv.append(0)
  # cross apex z, shield w covered with z outside triple
  for z in T:
   a,b=[u for u in T if u!=z]
   for w in sorted(cov[z]-set(T)):
    sel=model.NewBoolVar(f'c{bi}_{z}_{w}')
    q=model.NewIntVar(-2,2,f'qc{bi}_{z}_{w}')
    model.Add(x[a]+x[b]-x[z]-x[w]==13*q).only_enforce_if(sel)
    choices.append(sel);cv.append(1)
  model.AddBoolOr(choices)
  iscross=model.NewBoolVar(f'iscross{bi}')
  # iscross iff selected choice is cross; since exactly one enforced by BoolOr? BoolOr at least one, but equations incompatible maybe. Use reified sum.
  # Add exactly one explicitly for clean objective.
  model.Add(sum(choices)==1)
  model.Add(iscross==sum(sel for sel,cc in zip(choices,cv) if cc))
  crossvars.append(iscross)
 model.Minimize(sum(crossvars))
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=limit;solver.parameters.num_workers=8;solver.parameters.log_search_progress=True
 st=solver.Solve(model)
 print('status',solver.StatusName(st),'objective',solver.ObjectiveValue(),'bound',solver.BestObjectiveBound(),'x',[solver.Value(z) for z in x],flush=True)
 return solver.StatusName(st),solver.ObjectiveValue(),solver.BestObjectiveBound()
if __name__=='__main__':
 idx=int(sys.argv[1]);limit=int(sys.argv[2]) if len(sys.argv)>2 else 600
 print('row',idx,solve(rows[idx],limit),flush=True)
