import sys,random,collections,itertools,time
from ortools.sat.python import cp_model
sys.path.insert(0,'/tmp')
from validate_factor_exact import parse,bits,core_data

def goodcuts(blocks,pairs,balanced=True):
 bs=[set(bits(x)) for x in blocks];rep=collections.Counter(sum((list(b) for b in bs),[]))
 for v in range(13):rep[v]+=0
 neigh={v:set() for v in range(13)}
 for u,v in pairs:neigh[u].add(v);neigh[v].add(u)
 out=[]
 for mask in range(1<<13):
  if balanced and mask.bit_count() not in (6,7):continue
  ok=True
  for u,v in pairs:
   if ((mask>>u)^(mask>>v))&1:
    a,b=rep[u],rep[v]
    if a==b:continue
    low=u if a<b else v;diff=abs(a-b);side=(mask>>low)&1
    q=sum(((mask>>w)&1)==side for w in neigh[low])
    if q<diff:ok=False;break
  if ok:out.append(mask)
 return out,rep

def edge_lists(blocks,n=13,k=12):
 bs=[set(bits(x)) for x in blocks];forbid=[set() for _ in range(n)]
 for i,b in enumerate(bs):
  for v in b:forbid[v].add(i)
 return forbid

def color_stage(edges,forbid,fixed,k=12,tlim=2):
 # fixed dict vertex->set used colors
 model=cp_model.CpModel();x={}
 for ei,(u,v) in enumerate(edges):
  av=[c for c in range(k) if c not in forbid[u] and c not in forbid[v] and c not in fixed.get(u,set()) and c not in fixed.get(v,set())]
  if not av:return None,'empty'
  for c in av:x[ei,c]=model.NewBoolVar(f'x{ei}_{c}')
  model.Add(sum(x[ei,c] for c in av)==1)
 for v in range(13):
  for c in range(k):
   vs=[x[ei,c] for ei,(u,w) in enumerate(edges) if v in (u,w) and (ei,c) in x]
   if vs:model.Add(sum(vs)<=1)
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=tlim;solver.parameters.num_workers=1
 st=solver.Solve(model)
 if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):return None,'unsat'
 return {(u,v):c for ei,(u,v) in enumerate(edges) for c in range(12) if (ei,c) in x and solver.Value(x[ei,c])},'ok'

def testrow(blocks,pairs):
 cuts,rep=goodcuts(blocks,pairs,True)
 if not cuts:return 'nocut'
 forbid=edge_lists(blocks)
 for mask in cuts[:50]:
  cross=[];internal=[]
  for e in sorted(pairs):
   (cross if ((mask>>e[0])^(mask>>e[1]))&1 else internal).append(e)
  cw,st=color_stage(cross,forbid,{})
  if cw is None:return 'crossfail'
  used=collections.defaultdict(set)
  for (u,v),c in cw.items():used[u].add(c);used[v].add(c)
  iw,st2=color_stage(internal,forbid,used)
  if iw is not None:return 'ok'
 return 'intfail'
lines=open('/tmp/e19full/exact5_data/biglines_K5_d11.txt').read().splitlines();random.seed(52);ix=random.sample(range(len(lines)),50)
ct=collections.Counter();ex=[];t=time.time()
for i in ix:
 b=parse(lines[i]);cov,pairs,core=core_data(b);r=testrow(b,core);ct[r]+=1
 if r!='ok':ex.append((i,r))
print(ct,'bad examples',ex[:5],'time',time.time()-t)
