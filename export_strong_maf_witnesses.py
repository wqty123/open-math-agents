import collections,time,multiprocessing as mp,pickle,sys,os
from ortools.sat.python import cp_model

def bits(x):return [i for i in range(13) if x>>i&1]
def graphcolor(ms,k):
 n=len(ms);adj=[set() for _ in range(n)]
 for i in range(n):
  for j in range(i+1,n):
   if ms[i]&ms[j]:adj[i].add(j);adj[j].add(i)
 order=sorted(range(n),key=lambda i:-len(adj[i]));ass=[-1]*n
 def rec(q):
  if q==n:return True
  v=order[q];forbid={ass[u] for u in adj[v] if ass[u]>=0}
  for c in range(k):
   if c not in forbid:
    ass[v]=c
    if rec(q+1):return True
    ass[v]=-1
  return False
 return ass if rec(0) else None
def minkcolor(ms):
 for k in range(1,11):
  c=graphcolor(ms,k)
  if c is not None:return k,c
 return None,None

def solve_min(job):
 idx,ms=job;k,col=minkcolor(ms)
 target=12-k
 sup=[set() for _ in range(k)]
 for x,c in zip(ms,col):sup[c]|=set(bits(x))
 pc=set()
 for x in ms:
  vs=bits(x)
  for i in range(len(vs)):
   for j in range(i+1,len(vs)):pc.add((vs[i],vs[j]))
 edges=[];adj=[set() for _ in range(13)]
 for a in range(13):
  for b in range(a+1,13):
   if (a,b) not in pc:edges.append((a,b));adj[a].add(len(edges)-1);adj[b].add(len(edges)-1)
 deg=[len(adj[v]) for v in range(13)]
 model=cp_model.CpModel();x={}
 for ei,(a,b) in enumerate(edges):
  for c in range(k):
   if a not in sup[c] and b not in sup[c]:x[ei,c]=model.NewBoolVar('x')
 for ei in range(len(edges)):
  xs=[x[ei,c] for c in range(k) if (ei,c) in x]
  if xs:model.Add(sum(xs)<=1)
 for v in range(13):
  for c in range(k):
   xs=[x[ei,c] for ei in adj[v] if (ei,c) in x]
   if xs:model.Add(sum(xs)<=1)
 for v in range(13):
  xs=[x[ei,c] for ei in adj[v] for c in range(k) if (ei,c) in x]
  if xs:model.Add(sum(xs)>=deg[v]-target)
 model.Minimize(sum(x.values()))
 so=cp_model.CpSolver();so.parameters.max_time_in_seconds=3;so.parameters.num_workers=1
 st=so.Solve(model)
 if st not in (cp_model.OPTIMAL,cp_model.FEASIBLE):return (idx,None,None,None,str(st))
 chosen=[]
 for (ei,c),var in x.items():
  if so.Value(var):chosen.append((edges[ei][0],edges[ei][1],c))
 return (idx,k,col,chosen,str(st))

def loadrows():
 rows=[]
 for d in [6,7,8,9,10,11]:
  for line in open(f'/tmp/chromenum/chrom6_biglines_d{d}.txt'):
   z=line.split();rows.append((d,list(map(int,z[2:]))))
 return rows

def pack(rows,outs,path):
 # simple byte format: magic SMA1, uint32 count; per row k,u8 depth,u8 depth color nibbles? use 4-bit colors; edgecount u8; then edge bytes u,v,color nibbles packed 2 bytes? use 4+4+4 bits=12bits -> 1.5B awkward.
 # Easier self-describing byte prototype: per edge three uint4 packed in 12 bits big-end bitstream globally.
 bit=0;nb=0
 def put(x,w):
  nonlocal bit,nb
  bit|=x<<nb;nb+=w
 out=bytearray(b'SMA1')+len(outs).to_bytes(4,'little')
 # use fixed bitstream after header; decoder knows depth per row from source rows, stores only colors/edges. k<=7 ->3 bits/color, edge u/v 4+4,color3.
 # row header edge count one byte still byte-aligned for simplicity.
 body=bytearray()
 def flushbyte():
  nonlocal bit,nb,body
  while nb>=8:
   body.append(bit&255);bit>>=8;nb-=8
 def putbits(x,w):
  nonlocal bit,nb
  bit|=x<<nb;nb+=w;flushbyte()
 for (d,ms),(idx,k,col,chosen,st) in zip(rows,outs):
  assert len(ms)==len(col)
  putbits(k,3)
  for c in col:putbits(c,3)
  putbits(len(chosen),8)
  for a,b,c in chosen:
   putbits(a,4);putbits(b,4);putbits(c,3)
 if nb:body.append(bit&255)
 open(path,'wb').write(bytes(out)+bytes(body))
 return len(out)+len(body)

def main():
 rows=loadrows();print('rows',len(rows))
 t=time.time()
 with mp.Pool(8) as p:outs=p.map(solve_min,list(enumerate([ms for d,ms in rows])),chunksize=20)
 print('solve time',time.time()-t,'status',collections.Counter(o[4] for o in outs),'k',collections.Counter(o[1] for o in outs))
 pickle.dump(outs,open('/tmp/strong_maf_witnesses.pkl','wb'))
 size=pack(rows,outs,'/tmp/strong_maf_witnesses.bin')
 print('packed size',size,'edgecount dist',collections.Counter(len(o[3]) for o in outs).most_common())
if __name__=='__main__':main()
