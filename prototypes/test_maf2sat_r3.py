# corrected low-low candidate experiment: degree baseline uses all core pairs,
# while selectable edges are restricted to low-or-medium core pairs.
import sys,collections,multiprocessing as mp,time
sys.path.insert(0,'/tmp')
from validate_factor_exact import parse,core_data,bits
from ortools.sat.python import cp_model

def solve_ll(blocks,allpairs,cand,time_limit=3):
 n=13;k=5;m=len(blocks);pd=[0]*n
 for u,v in allpairs:pd[u]+=1;pd[v]+=1
 pairs=sorted(cand);model=cp_model.CpModel()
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
  hit=model.NewIntVar(0,13,f'hit{v}')
  model.Add(hit==sum(x[ei,c] for ei,e in enumerate(pairs) if v in e for c in range(k)))
  model.Add(pd[v]-hit<=8)
  z=model.NewBoolVar(f'sat{v}');model.Add(pd[v]-hit==8).OnlyEnforceIf(z);model.Add(pd[v]-hit!=8).OnlyEnforceIf(z.Not())
  sat.append(z)
 model.Add(sum(sat)<=2)
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=time_limit;solver.parameters.num_workers=1
 st=solver.Solve(model)
 if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):return None,st
 cols=[max(range(k),key=lambda c:solver.Value(col[b,c])) for b in range(m)]
 sel=[(pairs[ei],c) for (ei,c),v in x.items() if solver.Value(v)]
 return (cols,sel),st

def one(z):
 i,l=z;blocks=parse(l);cov,pairs,core=core_data(blocks)
 rep=collections.Counter(sum((bits(b) for b in blocks),[]))
 ll=[e for e in core if rep[e[0]]<=3 and rep[e[1]]<=3]
 w,st=solve_ll(blocks,core,ll)
 return i,len(rep),w is not None,st,rep,w
if __name__=='__main__':
 lines=open(sys.argv[1]).read().splitlines()[:int(sys.argv[2] if len(sys.argv)>2 else 100)]
 t=time.time()
 with mp.Pool(8) as p:res=p.map(one,list(enumerate(lines)),chunksize=1)
 print('n',len(res),'time',time.time()-t,collections.Counter((x[1],x[2]) for x in res),'bad',[x[0] for x in res if not x[2]][:20])
