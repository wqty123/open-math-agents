import numpy as np, itertools, sys, json, time
from scipy.optimize import milp, LinearConstraint, Bounds

def parse(l):return [[v for v in range(13) if int(x,16 if x.lower().startswith('0x') else 10)>>v&1] for x in l.split()[2:]]
# actually sample masks appear decimal/hex ambiguous; inspect later

def parse_mask(x):
 return int(x,0) if x.lower().startswith('0x') else int(x)

def blocks_from_line(l):
 p=l.split();out=[]
 for x in p[2:]:
  q=int(x,0) if x.lower().startswith('0x') else int(x)
  out.append([v for v in range(13) if q>>v&1])
 return out

def pairdeg(blocks):
 cov=set()
 for b in blocks:
  for x,y in itertools.combinations(sorted(b),2):cov.add((x,y))
 pd=[0]*13
 for i in range(13):
  for j in range(i+1,13):
   if (i,j) not in cov:pd[i]+=1;pd[j]+=1
 return pd

def solve_joint(blocks,k=5,time_limit=10,enforce_sat=True,sat_bound=2):
 n=13;m=len(blocks);C=13-k;pd=pairdeg(blocks);need=[max(0,x-C) for x in pd];risk=[x>=C for x in pd];Z=sum(risk)
 # vars x_ac, s_vc, t_vc, ne_c, u_v
 ix={};nn=0
 def add(name):
  nonlocal nn;ix[name]=nn;nn+=1
 for a in range(m):
  for c in range(k):add(('x',a,c))
 for v in range(n):
  for c in range(k):add(('s',v,c))
 for v in range(n):
  for c in range(k):add(('t',v,c))
 for c in range(k):add(('ne',c))
 for v in range(n):
  if risk[v]:add(('u',v))
 rows=[];lo=[];hi=[]
 def rowcoef():return np.zeros(nn)
 def row(vals,l,h):rows.append(vals);lo.append(l);hi.append(h)
 # each block exactly one color
 for a in range(m):
  r=rowcoef()
  for c in range(k):r[ix[('x',a,c)]]=1
  row(r,1,1)
 # adjacency different
 for a in range(m):
  for b in range(a):
   if set(blocks[a])&set(blocks[b]):
    for c in range(k):
     r=rowcoef();r[ix[('x',a,c)]]=1;r[ix[('x',b,c)]]=1;row(r,0,1)
 # support s = sum incident x; since incident blocks pairwise intersect, at most one per color
 for v in range(n):
  inc=[a for a,b in enumerate(blocks) if v in b]
  for c in range(k):
   r=rowcoef();r[ix[('s',v,c)]]=1
   for a in inc:r[ix[('x',a,c)]]-=1
   row(r,0,0)
 # t+s<=1
 for v in range(n):
  for c in range(k):
   r=rowcoef();r[ix[('t',v,c)]]=1;r[ix[('s',v,c)]]=1;row(r,0,1)
 # ne exactly presence of T: tc >= ne; tc <= n ne
 for c in range(k):
  r=rowcoef()
  for v in range(n):r[ix[('t',v,c)]]=1
  r[ix[('ne',c)]]-=1;row(r,0,np.inf)
  r=rowcoef()
  for v in range(n):r[ix[('t',v,c)]]=1
  r[ix[('ne',c)]]-=n;row(r,-np.inf,0)
 # conditional capacity lhs <= C + n(1-ne)
 for c in range(k):
  r=rowcoef()
  for v in range(n):r[ix[('t',v,c)]]=1;r[ix[('s',v,c)]]=1
  r[ix[('ne',c)]]+=n
  row(r,-np.inf,C+n)
 # degree lower bound and unsat propagation exact for positive vertices
 for v in range(n):
  r=rowcoef()
  for c in range(k):r[ix[('t',v,c)]]=1
  if risk[v]:
   r[ix[('u',v)]]=-1
   row(r,need[v],np.inf) # hits >= need+u; for pd=C this means hits >= u
  else: row(r,need[v],np.inf)
 # at most 2 saturated among positive-demand vertices
 if enforce_sat and Z>2:
  r=rowcoef()
  for v in range(n):
   if risk[v]:r[ix[('u',v)]]=1
  row(r,Z-sat_bound,np.inf)
 A=np.array(rows)
 c=np.zeros(nn)
 res=milp(c,constraints=LinearConstraint(A,lo,hi),bounds=Bounds(np.zeros(nn),np.ones(nn)),integrality=np.ones(nn),options={'time_limit':time_limit})
 if not res.success:return None,res
 def val(name):return res.x[ix[name]]>.5
 colors=[]
 for a in range(m):colors.append(next(c for c in range(k) if val(('x',a,c))))
 T=[[v for v in range(n) if val(('t',v,c))] for c in range(k)]
 return {'colors':colors,'T':T,'need':need,'pairdeg':pd},res

if __name__=='__main__':
 lines=open(sys.argv[1]).read().strip().splitlines()
 for i,l in enumerate(lines[:int(sys.argv[2] if len(sys.argv)>2 else 5)]):
  t=time.time();w,res=solve_joint(blocks_from_line(l),5)
  print(i,l.split()[0],bool(w),'time',round(time.time()-t,3),'nn',len(res.x) if hasattr(res,'x') and res.x is not None else '?')
  if w: print(' colors',w['colors'],'T',w['T'])
