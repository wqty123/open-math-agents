import sys,collections,multiprocessing as mp
sys.path.insert(0,'/tmp')
from validate_factor_exact import parse,core_data,bits
import test_joint_maf2sat as ts

def comps(n,ed):
 adj=[set() for _ in range(n)]
 for u,v in ed:adj[u].add(v);adj[v].add(u)
 seen=set();out=[]
 for i in range(n):
  if i in seen or not adj[i]:continue
  st=[i];seen.add(i);vs=[];es=0
  while st:
   x=st.pop();vs.append(x);es+=len(adj[x])
   for y in adj[x]:
    if y not in seen:seen.add(y);st.append(y)
  out.append((len(vs),es//2,max(len(adj[x]) for x in vs)))
 return out

def one(z):
 i,l=z;blocks=parse(l);rep=collections.Counter(sum((bits(b) for b in blocks),[]));cov,pairs,core=core_data(blocks)
 w,st=ts.solve_maf2sat(blocks,core,time_limit=3)
 if not w:return i,None
 cols,sel=w;ed=[e for e,c in sel]
 pd=[0]*13
 for e in core:pd[e[0]]+=1;pd[e[1]]+=1
 hit=[0]*13
 for e,c in sel:hit[e[0]]+=1;hit[e[1]]+=1
 sat=sum(1 for v in range(13) if pd[v]-hit[v]==8)
 own=[set() for _ in range(13)]
 for b,c0 in zip(blocks,cols):
  for v in bits(b):own[v].add(c0)
 lists=[]
 for e,c in sel:lists.append(5-len(own[e[0]]|own[e[1]]))
 return i,(len(ed),sat,max(lists),min(lists),tuple(sorted((rep[e[0]],rep[e[1]]) for e,c in sel)),tuple(sorted(comps(13,ed))))
lines=open('/tmp/d11rand1000.txt').read().splitlines()[:200]
with mp.Pool(8) as p:res=p.map(one,list(enumerate(lines)),chunksize=1)
print('fail',sum(x[1] is None for x in res))
print('edgecounts',collections.Counter(x[1][0] for x in res if x[1]))
print('minlist',collections.Counter(x[1][3] for x in res if x[1]))
print('comp patterns',collections.Counter(x[1][5] for x in res if x[1]).most_common(10))
print('endpoint types',collections.Counter(y for x in res if x[1] for y in x[1][4]))
