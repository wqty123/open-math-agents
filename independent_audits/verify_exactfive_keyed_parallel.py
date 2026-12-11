#!/usr/bin/env python3
# Parallel standalone verifier for row-keyed exact-five streams.  Same mathematical
# checks as verify_exactfive_keyed_standalone.py, with O(#pairs) properness checks.
import sys,json,gzip,collections,time,multiprocessing as mp

def verts(m):return [i for i in range(13) if m>>i&1]
def lean_pair_edges(n=13):return [(i,j) for j in range(n) for i in range(j)]
def parse_row(row):
 p=row.split();return int(p[0]),p[1],list(map(int,p[2:]))
def verify_exactfive(row,colstr,pairhex):
 depth,support,ms=parse_row(row)
 if len(colstr)!=len(ms):return False,'large length'
 try:bc=[int(x) for x in colstr]
 except Exception:return False,'large nondecimal'
 try:pc=[int(x,16) for x in pairhex]
 except Exception:return False,'pair nonhex'
 if any(not 0<=c<5 for c in bc):return False,'large range'
 if any(not 0<=c<13 for c in pc):return False,'pair range'
 bs=[set(verts(m)) for m in ms]
 if len(set(ms))!=len(ms):return False,'large duplicate'
 for m,b in zip(ms,bs):
  if not 3<=len(b)<=5:return False,('large size',m,len(b))
 for i in range(len(ms)):
  for j in range(i+1,len(ms)):
   if len(bs[i]&bs[j])>1:return False,('large nonlinear',i,j)
 cov=set()
 for A in bs:
  vs=sorted(A)
  for ii,u in enumerate(vs):
   for v in vs[ii+1:]:cov.add((u,v))
 pes=[e for e in lean_pair_edges() if e not in cov]
 if len(pc)!=len(pes):return False,('pair length',len(pc),len(pes))
 for i in range(len(bs)):
  for j in range(i+1,len(bs)):
   if bs[i]&bs[j] and bc[i]==bc[j]:return False,'large proper'
 uc=[0]*13
 for bi,A in enumerate(bs):
  for v in A:uc[bc[bi]]|=1<<v
 vcol=[0]*13
 for (u,v),c in zip(pes,pc):
  if (uc[c]>>u&1) or (uc[c]>>v&1):return False,('mixed',u,v,c)
  bit=1<<c
  if (vcol[u]&bit) or (vcol[v]&bit):return False,('pair proper',u,v,c)
  vcol[u]|=bit;vcol[v]|=bit
 return True,'ok'
def worker(lines):
 C=collections.Counter();rows=set();dup=0;n=0;bad=[]
 for line in lines:
  r=json.loads(line);n+=1
  if 'error' in r:C['error']+=1;continue
  row=r['row']
  if row in rows:dup+=1
  rows.add(row)
  z=verify_exactfive(row,r['c'],r['p'])
  C[(z[0],z[1] if not z[0] else 'ok')]+=1
  if not z[0] and len(bad)<5:bad.append((row,z))
 return C,rows,dup,n,bad
def main(path):
 t=time.time();chunk=[];chunks=[];total=0
 op=gzip.open if path.endswith('.gz') else open
 with op(path,'rt') as f:
  for line in f:
   chunk.append(line);total+=1
   if len(chunk)>=1000:chunks.append(chunk);chunk=[]
 if chunk:chunks.append(chunk)
 C=collections.Counter();allrows=set();dupchunks=0;n=0;bads=[]
 with mp.Pool(8) as pool:
  for c,rows,dup,nn,bad in pool.imap(worker,chunks):
   C.update(c);dupchunks+=dup;n+=nn;bads.extend(bad)
   # rows are expected disjoint across input order; count cross-chunk duplicate exactly
   before=len(allrows);allrows.update(rows)
   if len(allrows)-before<len(rows):C['cross_chunk_duplicate_rows']+=len(rows)-(len(allrows)-before)
 print('parallel standalone keyed exactfive',path,'records',n,'unique rows',len(allrows),'within-chunk duplicates',dupchunks,'result',C,'time',time.time()-t)
 if bads:print('sample bad',bads[:3])
if __name__=='__main__':main(sys.argv[1])
