import json,sys,glob
from functools import lru_cache

def decg6(s):
 n=ord(s[0])-63;a=[0]*n;z=0
 for j in range(1,n):
  for i in range(j):
   if (ord(s[1+z//6])-63)>>(5-z%6)&1:a[i]|=1<<j;a[j]|=1<<i
   z+=1
 return a

def coverk(cla,mask,k,n):
 # exact/at-most k clique cover in H; iterative recursion with memo
 @lru_cache(None)
 def rec(mask,k):
  if mask.bit_count()<=k:return True
  if k<=0:return False
  v=(mask&-mask).bit_length()-1
  for c in cla[v]:
   if c&mask==c and rec(mask&~c,k-1):return True
  return rec(mask&~(1<<v),k-1)
 return rec(mask,k)

def exactcrit(h,n):
 cla=[[] for _ in range(n)]
 for m in range(1,1<<n):
  if m.bit_count()<2:continue
  ok=True
  for i in range(n):
   if m>>i&1:
    for j in range(i+1,n):
     if (m>>j&1) and not (h[i]>>j&1):ok=False;break
   if not ok:break
  if ok:
   for i in range(n):
    if m>>i&1:cla[i].append(m)
 full=(1<<n)-1
 if not coverk(cla,full,6,n) or coverk(cla,full,5,n):return False
 return all(coverk(cla,full&~(1<<x),5,n) for x in range(n))

bad=[];total=0
files=sys.argv[1:] or sorted(glob.glob('/tmp/geowit/*.jsonl'))
for fn in files:
 for ln,line in enumerate(open(fn),1):
  total+=1;w=json.loads(line);n=w['n'];h=decg6(w['graph6']);g=[0]*n
  for i in range(n):
   for j in range(i+1,n):
    if not(h[i]>>j&1):g[i]|=1<<j;g[j]|=1<<i
  err=[]
  caps=w['caps'];cl=w['cliques']
  if len(caps)!=n or any(x<3 or x>5 for x in caps):err.append('caps')
  if sum(x*(x-1)//2-1 for x in caps)>23:err.append('cost')
  inc=[0]*n;covered=[0]*n
  for m in cl:
   z=m.bit_count()
   if z<2 or z>5:err.append('clique size')
   for a in range(n):
    if m>>a&1:
     inc[a]+=1
     for b in range(a+1,n):
      if m>>b&1:
       if not(g[a]>>b&1):err.append('nonedge clique')
       else:
        covered[a]+=1;covered[b]+=1
  # exact edge coverage counts per pair instead of degree-like above
  paircnt={}
  for m in cl:
   vs=[i for i in range(n) if m>>i&1]
   for ii,a in enumerate(vs):
    for b in vs[ii+1:]:paircnt[(a,b)]=paircnt.get((a,b),0)+1
  for i in range(n):
   for j in range(i+1,n):
    if (g[i]>>j&1) and paircnt.get((i,j),0)!=1:err.append('edge not exactly covered')
    if not(g[i]>>j&1) and paircnt.get((i,j),0):err.append('nonedge covered')
  if any(inc[i]>caps[i] for i in range(n)):err.append('capacity')
  # reconstruct blocks
  blocks=[0]*n;pt=0
  for m in cl:
   for i in range(n):
    if m>>i&1:blocks[i]|=1<<pt
   pt+=1
  for i in range(n):
   while blocks[i].bit_count()<caps[i]:
    blocks[i]|=1<<pt;pt+=1
  support=pt
  if support!=w['support'] or support>13:err.append('support')
  if [x.bit_count() for x in blocks]!=caps:err.append('block sizes')
  # exact intersection graph
  for i in range(n):
   for j in range(i+1,n):
    inter=(blocks[i]&blocks[j]).bit_count()
    if (g[i]>>j&1)!=(inter==1):err.append('reconstruct graph')
    if inter>1:err.append('nonlinear')
  # shadow K6
  import itertools
  for z in itertools.combinations(range(n),6):
   if all(g[i]>>j&1 for i,j in itertools.combinations(z,2)):err.append('shadow K6');break
  if not exactcrit(h,n):err.append('not exactcrit')
  if err:bad.append((fn,ln,w['graph6'],sorted(set(err))))
print('total',total,'bad',len(bad))
if total==0:
 print('ERROR: no witness records read');sys.exit(2)
if bad:
 print(*bad[:10],sep='\n');sys.exit(1)
