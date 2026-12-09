# joint proper 5-coloring + direct MAF with at most 2 saturated vertices
import sys,itertools
from ortools.sat.python import cp_model
sys.path.insert(0,'/tmp')
from validate_factor_exact import bits

def solve_maf2sat(blocks,pairs,time_limit=5):
 pairs=sorted(pairs)
 n=13;k=5;m=len(blocks)
 pd=[0]*n
 for u,v in pairs:pd[u]+=1;pd[v]+=1
 model=cp_model.CpModel()
 col={(b,c):model.NewBoolVar(f'col{b}_{c}') for b in range(m) for c in range(k)}
 for b in range(m):model.Add(sum(col[b,c] for c in range(k))==1)
 for a in range(m):
  for b in range(a+1,m):
   if set(bits(blocks[a]))&set(bits(blocks[b])):
    for c in range(k):model.Add(col[a,c]+col[b,c]<=1)
 x={(ei,c):model.NewBoolVar(f'x{ei}_{c}') for ei in range(len(pairs)) for c in range(k)}
 for ei in range(len(pairs)):model.Add(sum(x[ei,c] for c in range(k))<=1)
 for c in range(k):
  for v in range(n):
   vs=[x[ei,c] for ei,e in enumerate(pairs) if v in e]
   if vs:model.Add(sum(vs)<=1)
 for ei,e in enumerate(pairs):
  for endpoint in e:
   for b,mask in enumerate(blocks):
    if mask>>endpoint&1:
     for c in range(k):model.Add(x[ei,c]+col[b,c]<=1)
 sat=[]
 for v in range(n):
  hits=[]
  for ei,e in enumerate(pairs):
   if v in e:hits += [x[ei,c] for c in range(k)]
  hit=model.NewIntVar(0,13,f'hit{v}');model.Add(hit==sum(hits))
  model.Add(pd[v]-hit<=8)
  z=model.NewBoolVar(f'sat{v}');model.Add(pd[v]-hit==8).OnlyEnforceIf(z);model.Add(pd[v]-hit!=8).OnlyEnforceIf(z.Not())
  sat.append(z)
 model.Add(sum(sat)<=2)
 model.Minimize(sum(x.values()))
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=time_limit;solver.parameters.num_workers=1
 st=solver.Solve(model)
 if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):return None,st
 cols=[max(range(k),key=lambda c:solver.Value(col[b,c])) for b in range(m)]
 sel=[(pairs[ei],c) for (ei,c),v in x.items() if solver.Value(v)]
 return (cols,sel),st
if __name__=='__main__':
 from validate_factor_exact import parse,core_data
 lines=open('/tmp/biglines_K5_d11.txt').read().splitlines();z=int(sys.argv[1]) if len(sys.argv)>1 else 45639
 blocks=parse(lines[z]);cov,pairs,core=core_data(blocks)
 print(solve_maf2sat(blocks,core))
