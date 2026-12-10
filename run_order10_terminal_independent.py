# Independent terminal-exact order10 geometric scan: accept only excess 10/11.
import sys,time
from itertools import combinations
from collections import Counter
sys.path.insert(0,'/home/ubuntu')
import gen_sfdel1_standalone as sf
ns={}
exec(open('/tmp/compare_order10_positive_abstract.py').read().split("print('positive'")[0],ns)
cat=ns['cat'];hitset=ns['hitset']

def colorings3(h):
 n=len(h);order=sorted(range(n),key=lambda x:-h[x].bit_count());col=[-1]*n
 def rec(z):
  if z==n:
   yield tuple(col[x] for x in range(n));return
  v=order[z];used=0
  for u in range(n):
   if col[u]>=0 and h[v]>>u&1:used|=1<<col[u]
  for c in range(3):
   if not used>>c&1:
    col[v]=c;yield from rec(z+1);col[v]=-1
 yield from rec(0)

def terminal_witness(h):
 n=len(h);g=sf.compH(h)
 for c in colorings3(h):
  D={tuple(sorted(e)) for e in combinations(range(n),2) if (g[e[0]]>>e[1]&1) and c[e[0]]!=c[e[1]]}
  groups=[]
  for e in sorted(D):groups.append(e)
  for t in combinations(range(n),3):
   if len({c[x] for x in t})==3 and all(tuple(sorted(e)) in D for e in combinations(t,2)):groups.append(t)
  edgegroups={e:[] for e in D}
  for gi,gp in enumerate(groups):
   for e in combinations(sorted(gp),2):
    if tuple(sorted(e)) in edgegroups:edgegroups[tuple(sorted(e))].append(gi)
  if any(not z for z in edgegroups.values()):continue
  mem=[0]*n;covered=set();chosen=[];excess=0
  def rec2(excess):
   # excess monotone; above11 cannot become terminal
   if excess>11:return False
   if len(covered)==len(D):return excess in (10,11)
   bestopts=None
   for e in D-covered:
    av=[]
    for gi in edgegroups[e]:
     gp=groups[gi]
     if any(mem[x]>=2 for x in gp):continue
     if any(tuple(sorted(x)) in covered for x in combinations(sorted(gp),2)):continue
     av.append(gi)
    if not av:return False
    if bestopts is None or len(av)<len(bestopts):bestopts=av
   bestopts=sorted(bestopts,key=lambda gi:-len(groups[gi]))
   for gi in bestopts:
    gp=groups[gi];new=[]
    for x in gp:mem[x]+=1
    for ee in combinations(sorted(gp),2):
     ee=tuple(sorted(ee))
     if ee not in covered:covered.add(ee);new.append(ee)
    chosen.append(gi)
    if rec2(excess+len(gp)-1):return True
    chosen.pop()
    for ee in new:covered.remove(ee)
    for x in gp:mem[x]-=1
   return False
  if rec2(0):return True
 return False

feas=[];t0=time.time()
for j,h in enumerate(cat):
 if terminal_witness(h):feas.append(j)
print('feasible',feas,'count',len(feas),'time',round(time.time()-t0,2))
print('positive indices',sorted(hitset),'overlap',sorted(set(feas)&hitset),'nonposfeas',sorted(set(feas)-hitset))
