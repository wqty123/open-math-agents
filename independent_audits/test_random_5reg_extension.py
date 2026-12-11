# Random search: is every 1-factorizable 5-regular graph on14 vertices extendable to K14?
import networkx as nx,random
from ortools.sat.python import cp_model

def edgecolor(G,k,tl=2):
 edges=list(G.edges());model=cp_model.CpModel();x=[model.NewIntVar(0,k-1,f'e{i}') for i in range(len(edges))]
 for v in G.nodes:
  inc=[x[i] for i,(a,b) in enumerate(edges) if a==v or b==v]
  model.AddAllDifferent(inc)
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=tl;solver.parameters.num_workers=1
 st=solver.Solve(model)
 return st in (cp_model.OPTIMAL,cp_model.FEASIBLE),st,solver.WallTime()
rng=random.Random(6);stat={};tested=0;fact=0
for z in range(30):
 while True:
  G=nx.random_regular_graph(5,14,seed=rng.randrange(1<<30))
  if nx.is_connected(G):break
 ok5,st5,t5=edgecolor(G,5,1)
 if ok5:
  fact+=1
  C=nx.complement(G) # 8-regular
  ok8,st8,t8=edgecolor(C,8,3)
  stat[(ok5,ok8,str(st8))]=stat.get((ok5,ok8,str(st8)),0)+1
  print('factorizable case',fact,'comp8',ok8,st8,'times',t5,t8,flush=True)
 else:stat[(False,None,'')]=stat.get((False,None,''),0)+1
 tested+=1
print('SUMMARY tested',tested,'factorizable5',fact,'stat',stat)
