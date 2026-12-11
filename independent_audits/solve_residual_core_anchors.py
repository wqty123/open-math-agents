# Anchored weight certificates for canonical residual leaf-peel core types.
from ortools.sat.python import cp_model
import time,json

def verts(m):return [v for v in range(13) if m>>v&1]
def solveN(ms,timelimit=2):
 tri=[verts(m) for m in ms];nb=len(ms)
 cov=[set() for _ in range(13)]
 for T in tri:
  for a in T:
   for b in T:
    if a!=b:cov[a].add(b)
 model=cp_model.CpModel()
 x=[model.NewIntVar(0,12,f'x{v}') for v in range(13)]
 model.AddAllDifferent(x)
 colors=[model.NewIntVar(0,12,f'c{i}') for i in range(nb)]
 metas=[]
 for i,T in enumerate(tri):
  poss=[]
  for z in T:
   ep=[v for v in T if v!=z]
   poss.append(('L',ep[0],ep[1],z,z))
   for w in sorted(cov[z]):
    if w!=z:poss.append(('C',ep[0],ep[1],z,w))
  sels=[]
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
  return res,dt,xv,cv,ch
 return res,dt,None,None,None

def audit(rec):
 ms=rec['residual_blocks'];tri=[verts(m) for m in ms];xv=rec['weights'];cv=rec['colors'];bad=[]
 if len(set(xv))!=13:bad.append('inj')
 for i,a in enumerate(rec['anchors']):
  x0=a['endpoint1'];y=a['endpoint2'];z=a['apex'];w=a['shield']
  if (xv[x0]+xv[y]-xv[z]-xv[w])%13:bad.append(('eq',i))
  if sorted({x0,y,z})!=sorted(tri[i]):bad.append(('triple',i))
  if a['shape']=='C' and (z==w or not any(z in T and w in T for T in tri)):bad.append(('shield',i))
  if (xv[x0]+xv[y])%13!=cv[i]:bad.append(('color',i))
 for i in range(len(ms)):
  for j in range(i+1,len(ms)):
   if set(tri[i])&set(tri[j]) and cv[i]==cv[j]:bad.append(('proper',i,j))
 return bad

rows=[]
for line in open('/tmp/leafcensus/d11s13_leafpeel_types.txt'):
 p=line.strip().split()
 if len(p)<6 or not p[0].isdigit():continue
 typ,count,resm,first=int(p[0]),int(p[1]),int(p[2]),int(p[3]);ms=list(map(int,p[5:]))
 if resm<=8:rows.append((typ,count,resm,first,ms))
out=[];stat={};badall=[];st=time.time()
for typ,count,resm,first,ms in rows:
 res,dt,xv,cv,ch=solveN(ms)
 stat[str(res)]=stat.get(str(res),0)+1
 rec={'type':typ,'count':count,'resm':resm,'firstrow':first,'residual_blocks':ms,'status':str(res),'time':dt}
 if xv is not None:
  rec['weights']=xv;rec['colors']=cv
  rec['anchors']=[{'block':i,'shape':p[0],'endpoint1':p[1],'endpoint2':p[2],'apex':p[3],'shield':p[4]} for i,(pi,p) in enumerate(ch)]
  rec['cross_count']=sum(p[0]=='C' for pi,p in ch)
  bad=audit(rec)
  if bad:badall.append((typ,bad))
 out.append(rec)
 print('type',typ,'resm',resm,'status',res,'time',round(dt,3),'cross',rec.get('cross_count'),'bad',bad if xv else '-',flush=True)
with open('/tmp/residual_le8_anchor_weight_certs.jsonl','w') as f:
 for rec in out:f.write(json.dumps(rec,separators=(',',':'))+'\n')
print('SUMMARY types',len(rows),'stat',stat,'bad',len(badall),'time',time.time()-st)
