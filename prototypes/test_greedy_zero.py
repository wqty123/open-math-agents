import sys,itertools,collections,multiprocessing as mp,time
sys.path.insert(0,'/tmp/maflib')
import check_maf
from maf_witness import validate_witness

def parse(l):return [[v for v in range(13) if int(x)>>v&1] for x in l.split()[2:]]

def dsatur(blocks,k=5):
 m=len(blocks);adj=[set() for _ in range(m)]
 for i in range(m):
  for j in range(i+1,m):
   if set(blocks[i])&set(blocks[j]):adj[i].add(j);adj[j].add(i)
 col=[-1]*m
 order=[]
 def bt(pos):
  if pos==m:return col.copy()
  # recompute most saturated uncolored
  v=max((x for x in range(m) if col[x]<0),key=lambda x:(len({col[y] for y in adj[x] if col[y]>=0}),len(adj[x])))
  for c in range(k):
   if all(col[u]!=c for u in adj[v] if col[u]>=0):
    col[v]=c
    r=bt(pos+1)
    if r:return r
  col[v]=-1
  return None
 return bt(0)

def greedy(blocks):
 edges,nb,core=check_maf.core_edges(blocks)
 pairset={tuple(sorted(edges[i])) for i in core if len(edges[i])==2}
 pd=[0]*13
 for e in pairset:pd[e[0]]+=1;pd[e[1]]+=1
 cols=dsatur(blocks)
 if cols is None:return None,'nocol'
 k=5;bs=[set(b) for b in blocks];S=[set() for _ in range(k)]
 for b,c in zip(blocks,cols):S[c]|=set(b)
 need=[max(0,x-7) for x in pd] # hits needed for residual <=7
 matches=[[] for _ in range(k)];usededges=set()
 order=sorted(range(k),key=lambda c:len(S[c]))
 for c in order:
  cand=[]
  for e in pairset-usededges:
   u,v=e
   if u in S[c] or v in S[c]:continue
   gain=min(1,need[u])+min(1,need[v])
   # prioritize current need, then high total degree need
   key=(gain,need[u]+need[v])
   cand.append((key,e))
  chosen=[];usedv=set()
  for key,e in sorted(cand,reverse=True):
   u,v=e
   if u in usedv or v in usedv:continue
   # skip completely useless edges unless still unsaturated global; useful if either endpoint needs hit
   if need[u]==0 and need[v]==0:continue
   chosen.append(e);usedv.add(u);usedv.add(v);usededges.add(e)
   need[u]-=1;need[v]-=1
  matches[c]=chosen
 if max(need)>0:return None,'miss'+str((need,list(map(len,matches))))
 wit={'k':k,'colors':cols,'matches':matches}
 ok,msg=validate_witness(blocks,wit)
 return wit,'ok' if ok else 'invalid'+msg

def one(z):
 i,l=z;w,m=greedy(parse(l));return i,m,w
if __name__=='__main__':
 lines=open(sys.argv[1]).read().splitlines()[:int(sys.argv[2] if len(sys.argv)>2 else 100)]
 t=time.time()
 with mp.Pool(8) as p:res=p.map(one,list(enumerate(lines)),chunksize=1)
 from collections import Counter
 print('n',len(res),'ok',sum(m=='ok' for i,m,w in res),'time',time.time()-t,Counter(m.split('(')[0] for i,m,w in res),'bad',[i for i,m,w in res if m!='ok'][:10])
