import sys,math
from itertools import permutations
from collections import defaultdict

def automorphisms(ms):
 out=[]
 for bp in permutations(range(5)):
  ok=True
  for i in range(5):
   if ms[i].bit_count()!=ms[bp[i]].bit_count():ok=False;break
   for j in range(i+1,5):
    if (ms[i]&ms[j]).bit_count()!=(ms[bp[i]]&ms[bp[j]]).bit_count():ok=False;break
   if not ok:break
  if not ok:continue
  cls=defaultdict(list)
  for v in range(13):
   r=sum((1<<i) for i,B in enumerate(ms) if B>>v&1);cls[r].append(v)
  groups=[]
  for r,vs in cls.items():
   nr=0
   for i in range(5):
    if r>>i&1:nr|=1<<bp[i]
   if nr not in cls or len(cls[nr])!=len(vs):break
   groups.append((vs,cls[nr]))
  else:
   # product of independent bijections inside each replication class
   cur=[tuple([None]*13)]
   for src,dst in groups:
    new=[]
    for perm in permutations(dst):
     for base in cur:
      z=list(base);ok=True
      for a,b in zip(src,perm):
       if z[a] is not None:ok=False;break
       z[a]=b
      if ok:new.append(tuple(z))
    cur=new
   out.extend(cur)
 return sorted(set(out))
if __name__=='__main__':
 ms=list(map(int,sys.argv[1:6]));au=automorphisms(ms)
 print(len(au))
 for p in au:print(' '.join(map(str,p)))
