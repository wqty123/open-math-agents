# Hierarchy-aware anchored CP test: a cross shield for block B must be present when B is reinserted.
from ortools.sat.python import cp_model
import struct,time,random

def verts(m):return [v for v in range(13) if m>>v&1]
def solve_hier(ms,seq,resm,timelimit=3):
 nb=len(ms);tri=[verts(m) for m in ms]
 ndel=nb-resm
 delpos=[(seq>>(4*i))&15 for i in range(ndel)]
 deleted=set(delpos)
 # reverse insertion time: residual core 0, last peeled block inserted first among attachments
 timepos={i:0 for i in range(nb) if i not in deleted}
 for k,i in enumerate(reversed(delpos),1):timepos[i]=k
 cov=[set() for _ in range(13)]
 for T in tri:
  for a in T:
   for b in T:
    if a!=b:cov[a].add(b)
 # shield vertices allowed only if some co-covering block is no later than this block
 allowed=[]
 for i,T in enumerate(tri):
  ai=[]
  for z in T:
   s=set()
   for w in cov[z]:
    if w==z:continue
    if any(j!=i and z in tri[j] and w in tri[j] and timepos[j]<=timepos[i] for j in range(nb)):s.add(w)
   ai.append(s)
  allowed.append(ai)
 model=cp_model.CpModel();x=[model.NewIntVar(0,12,f'x{v}') for v in range(13)];model.AddAllDifferent(x)
 colors=[model.NewIntVar(0,12,f'c{i}') for i in range(nb)];metas=[];posscount=[]
 for i,T in enumerate(tri):
  poss=[]
  for zi,z in enumerate(T):
   ep=[v for v in T if v!=z]
   poss.append(('L',ep[0],ep[1],z,z))
   for w in sorted(allowed[i][zi]):poss.append(('C',ep[0],ep[1],z,w))
  posscount.append(len(poss));sels=[]
  for pi,(typ,a,b,z,w) in enumerate(poss):
   sel=model.NewBoolVar(f's{i}_{pi}');sels.append(sel)
   q=model.NewIntVar(-2,2,f'q{i}_{pi}')
   model.Add(x[a]+x[b]-x[z]-x[w]==13*q).only_enforce_if(sel)
   qc=model.NewIntVar(0,2,f'qc{i}_{pi}')
   model.Add(colors[i]+13*qc==x[a]+x[b]).only_enforce_if(sel)
  model.Add(sum(sels)==1);metas.append((poss,sels))
 for i in range(nb):
  for j in range(i+1,nb):
   if set(tri[i])&set(tri[j]):model.Add(colors[i]!=colors[j])
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=timelimit
 st=time.time();res=solver.Solve(model);dt=time.time()-st
 if res in (cp_model.OPTIMAL,cp_model.FEASIBLE):
  xv=[solver.Value(z) for z in x];cv=[solver.Value(z) for z in colors]
  ch=[]
  for i,(poss,sels) in enumerate(metas):
   pi=next(k for k,z in enumerate(sels) if solver.Value(z));ch.append((pi,poss[pi]))
  return res,dt,xv,cv,ch,timepos,posscount
 return res,dt,None,None,None,timepos,posscount
rows=[]
for line in open('/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt'):
 p=line.split()
 if p[1]=='1fff':rows.append([int(x) for x in p[2:13]])
ext=open('/tmp/leafcensus/d11s13_leafpeel_extstream.bin','rb').read()
# deterministic pseudo-random sample of 100 rows
random.seed(7);idxs=random.sample(range(len(rows)),100)
stat={};tot=0;fails=[];crosshist={}
for z in idxs:
 rec=ext[z*32:(z+1)*32];typ,resm,init,active,seq=struct.unpack_from('<IBBHQ',rec)
 res,dt,xv,cv,ch,tp,pc=solve_hier(rows[z],seq,resm)
 stat[str(res)]=stat.get(str(res),0)+1;tot+=dt
 if ch:crosshist[sum(p[0]=='C' for pi,p in ch)]=crosshist.get(sum(p[0]=='C' for pi,p in ch),0)+1
 else:fails.append((z,typ,resm,init,dt,pc))
 print(z,'res',res,'time',round(dt,2),'resm',resm,'cross',sum(p[0]=='C' for pi,p in ch) if ch else '-',flush=True)
print('SUMMARY stat',stat,'avg',tot/len(idxs),'fails',len(fails),'crosshist',crosshist)
print('fail examples',fails[:10])
