#!/usr/bin/env python3
"""Standalone verifier for row-keyed exact-five certificate streams.

Schema expected per JSON record: row, c, p.  This verifier deliberately does not
use the scanner's exec-chain.  Unlike the prototype mirror, it also validates
large-block input legality (distinct, size 3..5, pairwise intersection <=1).
"""
import sys,json,gzip,collections,time

def verts(m):return [i for i in range(13) if m>>i&1]
def lean_pair_edges(n=13):return [(i,j) for j in range(n) for i in range(j)]
def parse_row(row):
 p=row.split();return int(p[0]),p[1],list(map(int,p[2:]))
def verify_exactfive(row,colstr,pairhex,check_large=True):
 depth,support,ms=parse_row(row)
 if len(colstr)!=len(ms):return False,'large length'
 try:bc=[int(x) for x in colstr]
 except Exception:return False,'large nondecimal'
 try:pc=[int(x,16) for x in pairhex]
 except Exception:return False,'pair nonhex'
 if any(not 0<=c<5 for c in bc):return False,'large range'
 if any(not 0<=c<13 for c in pc):return False,'pair range'
 bs=[set(verts(m)) for m in ms]
 if check_large:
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
 # proper large
 for i in range(len(bs)):
  for j in range(i+1,len(bs)):
   if bs[i]&bs[j] and bc[i]==bc[j]:return False,'large proper'
 # union of vertices in each large color, for mixed avoidance
 uc=[0]*13
 for bi,A in enumerate(bs):
  for v in A:uc[bc[bi]]|=1<<v
 # proper pair and mixed avoidance
 pos=list(zip(pes,pc))
 for x,(e,c) in enumerate(pos):
  u,v=e
  if (uc[c]>>u&1) or (uc[c]>>v&1):return False,('mixed',u,v,c)
  uu,vv=e
  for (aa,bb),d in pos[x+1:]:
   if len({uu,vv,aa,bb})<4 and c==d:return False,('pair proper',e,(aa,bb),c)
 return True,'ok'
def main(path):
 C=collections.Counter();rows=set();dup=0;n=0;t=time.time()
 op=gzip.open if path.endswith('.gz') else open
 with op(path,'rt') as f:
  for line in f:
   r=json.loads(line);n+=1
   if 'error' in r:C['error']+=1;continue
   row=r['row']
   if row in rows:dup+=1
   rows.add(row)
   z=verify_exactfive(row,r['c'],r['p'])
   C[(z[0],z[1] if not z[0] else 'ok')]+=1
 print('standalone keyed exactfive',path,'records',n,'unique rows',len(rows),'duplicates',dup,'result',C,'time',time.time()-t)
if __name__=='__main__':main(sys.argv[1])
