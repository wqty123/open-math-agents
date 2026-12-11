#!/usr/bin/env python3
# Parallel implementation of the same endpoint semantics as
# verify_stronglow_keyed_standalone.py (no scanner exec-chain dependency).
import sys,json,gzip,collections,time,multiprocessing as mp

def verts(m):return [i for i in range(13) if m>>i&1]
def parse_row(row):
 p=row.split();return int(p[0]),p[1].lower(),list(map(int,p[2:]))
def verify(row,colstr,wstr):
 depth,support,ms=parse_row(row)
 bs=[set(verts(m)) for m in ms];cov=set()
 for bi,b in enumerate(bs):
  vs=sorted(b)
  for ii,u in enumerate(vs):
   for v in vs[ii+1:]:cov.add((u,v))
 edges=[e for e in ((i,j) for j in range(13) for i in range(j)) if e not in cov]
 gd=[0]*13;adj=[set() for _ in range(13)]
 for u,v in edges:gd[u]+=1;gd[v]+=1;adj[u].add(v);adj[v].add(u)
 if len(colstr)!=len(ms):return False,'large length'
 try:col=[int(x) for x in colstr]
 except Exception:return False,'large nondecimal'
 if any(not 0<=c<5 for c in col):return False,'large palette'
 if len(set(ms))!=len(ms):return False,'large duplicate'
 for m,b in zip(ms,bs):
  if not 3<=len(b)<=5:return False,('large size',m,len(b))
 for i in range(len(bs)):
  for j in range(i+1,len(bs)):
   if bs[i]&bs[j] and col[i]==col[j]:return False,'largecolor'
   if len(bs[i]&bs[j])>1:return False,('large nonlinear',i,j)
 forb=[set() for _ in range(13)]
 for bi,b in enumerate(bs):
  for x in b:forb[x].add(col[bi])
 if len(wstr)%3:return False,'badlen'
 deg=[0]*13;seen=set();incol=[set() for _ in range(13)]
 for k in range(0,len(wstr),3):
  try:u=int(wstr[k],16);v=int(wstr[k+1],16);c=int(wstr[k+2])
  except Exception:return False,('bad edge encoding',k)
  key=(min(u,v),max(u,v))
  if key in seen:return False,'edge twice'
  seen.add(key)
  if u>=13 or v>=13 or u==v or v not in adj[u]:return False,('nonpair',u,v)
  if not 0<=c<5:return False,('pair palette',u,v,c)
  if c in forb[u] or c in forb[v]:return False,('forbidden',u,v,c)
  if c in incol[u] or c in incol[v]:return False,('repeatcolor',u,v,c)
  incol[u].add(c);incol[v].add(c);deg[u]+=1;deg[v]+=1
 for v in range(13):
  target=max(0,gd[v]-7)
  if deg[v]<target:return False,('targetdeg',v,deg[v],target,gd[v])
 return True,'ok'
def worker(lines):
 C=collections.Counter();rows=set();dup=0;n=0;bad=[]
 for line in lines:
  r=json.loads(line);n+=1
  if 'error' in r:C['error']+=1;continue
  row=r['row']
  if row in rows:dup+=1
  rows.add(row)
  z=verify(row,r['c'],r['w'])
  C[(z[0],z[1] if not z[0] else 'ok')]+=1
  if not z[0] and len(bad)<3:bad.append((row,z))
 return C,rows,dup,n,bad
def main(path):
 t=time.time();chunks=[];chunk=[];total=0
 op=gzip.open if path.endswith('.gz') else open
 with op(path,'rt') as f:
  for line in f:
   chunk.append(line);total+=1
   if len(chunk)>=1000:chunks.append(chunk);chunk=[]
 if chunk:chunks.append(chunk)
 C=collections.Counter();allrows=set();dup=0;n=0;bads=[]
 with mp.Pool(8) as pool:
  for c,rows,d,nn,bad in pool.imap(worker,chunks):
   C.update(c);dup+=d;n+=nn;bads.extend(bad)
   before=len(allrows);allrows.update(rows)
   if len(allrows)-before<len(rows):C['cross_chunk_duplicate_rows']+=len(rows)-(len(allrows)-before)
 print('parallel standalone keyed stronglow',path,'records',n,'unique rows',len(allrows),'within-chunk duplicates',dup,'result',C,'time',time.time()-t)
 if bads:print('sample bad',bads[:2])
if __name__=='__main__':main(sys.argv[1])
