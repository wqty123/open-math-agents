import sys,collections,multiprocessing as mp,time
sys.path.insert(0,'/tmp')
from test_zero_sat import parse

def balcol(blocks,k=5,cap=3):
 m=len(blocks);adj=[set() for _ in range(m)]
 for i in range(m):
  si=set(blocks[i])
  for j in range(i+1,m):
   if si&set(blocks[j]):adj[i].add(j);adj[j].add(i)
 col=[-1]*m;cnt=[0]*k
 def bt(n):
  if n==m:return True
  best=-1;optsbest=None
  for v in range(m):
   if col[v]>=0:continue
   forbid={col[u] for u in adj[v] if col[u]>=0}
   opts=[c for c in range(k) if cnt[c]<cap and c not in forbid]
   if best<0 or len(opts)<len(optsbest):best=v;optsbest=opts
   if not opts:return False
   if len(opts)==1:break
  v=best
  for c in optsbest:
   col[v]=c;cnt[c]+=1
   if bt(n+1):return True
   cnt[c]-=1;col[v]=-1
  return False
 return bt(0)

def chunk(z):
 a,b=z;bad=[];n=0
 with open('/tmp/e19full/exact5_data/biglines_K5_d11.txt') as f:
  for i,l in enumerate(f):
   if i<a:continue
   if i>=b:break
   n+=1
   if not balcol(parse(l)):bad.append(i)
 return n,bad
if __name__=='__main__':
 N=1127335;P=16;step=(N+P-1)//P
 t=time.time()
 with mp.Pool(P) as p:res=p.map(chunk,[(i,min(N,i+step)) for i in range(0,N,step)])
 print('total',sum(x[0] for x in res),'ok',sum(x[0]-len(x[1]) for x in res),'bad',sum(len(x[1]) for x in res),'time',time.time()-t)
 print('badidx',sum((x[1] for x in res),[])[:20])
