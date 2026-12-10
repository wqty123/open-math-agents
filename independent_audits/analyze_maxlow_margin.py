# analyze margins/color saturation in exact maxlow depth11 samples
exec(open('/tmp/greedy_lowcolor_test.py').read().split('path=sys.argv')[0])
from ortools.sat.python import cp_model
from collections import Counter,defaultdict

def maxlow_colors(pairs,sup,forb):
 edges=[];lists=[]
 for v,w in pairs:
  av=[c for c in range(5) if c not in forb[v] and c not in forb[w]]
  if av:edges.append((v,w));lists.append(av)
 m=cp_model.CpModel();x={}
 for ei,av in enumerate(lists):
  for c in av:x[ei,c]=m.NewBoolVar(f'x{ei}_{c}')
 for ei,av in enumerate(lists):m.Add(sum(x[ei,c] for c in av)<=1)
 for v in sup:
  for c in range(5):
   terms=[x[ei,c] for ei,(a,b) in enumerate(edges) if (v==a or v==b) and (ei,c) in x]
   if terms:m.Add(sum(terms)<=1)
 m.Maximize(sum(x.values()))
 solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=2
 st=solver.Solve(m)
 col=[]
 for ei,e in enumerate(edges):
  for c in lists[ei]:
   if (ei,c) in x and solver.Value(x[ei,c]):col.append((e[0],e[1],c))
 return col

def analyze(path,lim):
 margins=Counter(); satcounts=Counter(); cases=[]
 cnt=0
 for ms in parse(path):
  sup,pairs,pd,rep,forb=setup(ms)
  if len(sup)!=13:continue
  hi=[v for v in sup if pd[v]>=8];cls=[rep[v] for v in hi]
  if not(1 in cls and any(x>=2 for x in cls)):continue
  cnt+=1
  if cnt>lim:break
  col=maxlow_colors(pairs,sup,forb)
  inc=Counter(); used=defaultdict(set)
  for a,b,c in col:inc[a]+=1;inc[b]+=1;used[a].add(c);used[b].add(c)
  for v in sup:
   if pd[v] in (9,10):
    margin=inc[v]-(pd[v]-8)
    margins[(pd[v],margin)]+=1
    D=rep[v]+inc[v];O=set(range(5))-forb[v]-used[v]
    # residual uncolored neighbors
    sel={tuple(sorted((a,b))) for a,b,c in col}
    rn=[u for a,b in pairs if (a==v and (u:=b) or b==v and (u:=a)) and tuple(sorted((v,u))) not in sel]
    sat=[]
    for u in rn:
     Du=rep[u]+inc[u]
     if Du==5:sat.append(u)
    satcounts[(pd[v],margin,len(rn),len(sat))]+=1
    if margin==0 and len(cases)<3:
     cases.append((ms,v,pd[v],rep[v],inc[v],sorted(O),len(rn),len(sat),sorted((u,rep[u],inc[u],sorted(forb[u]),sorted(used[u])) for u in rn)))
 print('margins',margins)
 print('sat top',satcounts.most_common(12))
 print('cases',cases[:1])
analyze('/home/ubuntu/biglines_K5_d11.txt',100)
