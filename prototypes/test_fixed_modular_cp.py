import sys,itertools,multiprocessing as mp,time
sys.path.insert(0,'/home/ubuntu')
from ortools.sat.python import cp_model
import check_maf
n=13
factors=[[tuple(sorted(((r+i)%n,(r-i)%n))) for i in range(1,7)] for r in range(n)]
def parse(l):return [[v for v in range(13) if int(x)>>v&1] for x in l.split()[2:]]
def solve_fixed(blocks,fs=range(5),timelimit=3):
 # strict core candidate edges, fixed ordered factors fs[c] assigned to color c
 edges,nb,core=check_maf.core_edges(blocks)
 if any(i not in core for i in range(nb)):return None,'badcore'
 pairset={tuple(sorted(edges[i])) for i in core if len(edges[i])==2}
 m=nb;k=len(fs);bs=[set(b) for b in blocks]
 model=cp_model.CpModel();eq={(a,c):model.NewBoolVar(f'e{a}_{c}') for a in range(m) for c in range(k)}
 for a in range(m):model.Add(sum(eq[a,c] for c in range(k))==1)
 for a in range(m):
  for b in range(a+1,m):
   if bs[a]&bs[b]:
    for c in range(k):model.Add(eq[a,c]+eq[b,c]<=1)
 inS={(v,c):model.NewBoolVar(f's{v}_{c}') for v in range(n) for c in range(k)}
 for v in range(n):
  inc=[a for a,b in enumerate(blocks) if v in b]
  for c in range(k):
   lits=[eq[a,c] for a in inc]
   if lits:
    model.AddBoolOr(lits).OnlyEnforceIf(inS[v,c]);model.AddBoolAnd([x.Not() for x in lits]).OnlyEnforceIf(inS[v,c].Not())
   else:model.Add(inS[v,c]==0)
 sel=[];incv=[[] for _ in range(n)]
 for c,r in enumerate(fs):
  for e in factors[r]:
   if e not in pairset:continue
   u,v=e;z=model.NewBoolVar(f'x{c}_{u}_{v}')
   model.AddBoolAnd([inS[u,c].Not(),inS[v,c].Not()]).OnlyEnforceIf(z)
   model.AddBoolOr([inS[u,c],inS[v,c]]).OnlyEnforceIf(z.Not())
   sel.append((c,e,z));incv[u].append(z);incv[v].append(z)
 pd=[0]*n
 for e in pairset:pd[e[0]]+=1;pd[e[1]]+=1
 res=[];sat=[]
 for v in range(n):
  rv=model.NewIntVar(0,n,f'r{v}');model.Add(rv==pd[v]-sum(incv[v]));model.Add(k+rv<=13)
  sv=model.NewBoolVar(f'q{v}');model.Add(k+rv==13).OnlyEnforceIf(sv);model.Add(k+rv!=13).OnlyEnforceIf(sv.Not())
  res.append(rv);sat.append(sv)
 # ignore forest initially; validate afterward
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=timelimit;solver.parameters.num_workers=1
 from maf_witness import validate_witness
 for it in range(30):
  rc=solver.Solve(model)
  if rc not in (cp_model.OPTIMAL,cp_model.FEASIBLE):return None,'nosol'
  cols=[next(c for c in range(k) if solver.Value(eq[a,c])) for a in range(m)]
  S=[set() for c in range(k)]
  for b,c in zip(blocks,cols):S[c]|=set(b)
  matches=[]
  for c,r in enumerate(fs):
   matches.append([e for e in factors[r] if e in pairset and e[0] not in S[c] and e[1] not in S[c]])
  wit={'k':k,'colors':cols,'matches':matches}
  ok,msg=validate_witness(blocks,wit)
  if ok:return wit,'ok'
  if not msg.startswith('cyclic'):return None,'invalid-'+msg
  selected={e for mat in matches for e in mat}
  pdv=[0]*n
  for e in pairset:pdv[e[0]]+=1;pdv[e[1]]+=1
  deg=[0]*n
  for e in selected:deg[e[0]]+=1;deg[e[1]]+=1
  satv=[v for v in range(n) if k+pdv[v]-deg[v]==13]
  red=[e for e in pairset-selected if e[0] in satv and e[1] in satv]
  cyc=check_maf.cycles_in_graph(satv,red)
  if not cyc:return None,'invalid-cyclic-undetected'
  zmap={(c,e):z for c,e,z in sel}
  lits=[]
  cyc_edges=[]
  for ii in cyc:
   e=red[ii];cyc_edges.append(e)
   for c,r in enumerate(fs):
    if e in factors[r] and (c,e) in zmap:lits.append(zmap[c,e])
  for v in set(sum(([u,w] for u,w in cyc_edges),[])):lits.append(sat[v].Not())
  if not lits:return None,'cycle-no-lits'
  model.AddBoolOr(lits)
 return None,'cycle-iter-limit'
def one(l):
 b=parse(l);w,msg=solve_fixed(b)
 return msg,w
if __name__=='__main__':
 lines=open(sys.argv[1]).read().splitlines()
 import random;random.seed(3);random.shuffle(lines);lines=lines[:int(sys.argv[2] if len(sys.argv)>2 else 100)]
 t=time.time()
 with mp.Pool(8) as p:res=p.map(one,lines,chunksize=1)
 from collections import Counter
 print('n',len(res),'ok',sum(m=='ok' for m,w in res),'time',time.time()-t,Counter(m for m,w in res).most_common(8));print('badids',[i for i,(m,w) in enumerate(res) if m!='ok'][:20])
