#!/usr/bin/env python3
# Independent order9 terminal geometric scan for all three residual contexts.
import sys,time,json,pickle
from itertools import combinations
from collections import Counter
from multiprocessing import Pool

def dec(s):
 n=ord(s[0])-63;a=[0]*n;z=0
 for j in range(1,n):
  for i in range(j):
   if (ord(s[1+z//6])-63)>>(5-z%6)&1:a[i]|=1<<j;a[j]|=1<<i
   z+=1
 return tuple(a)
def comp(h):
 n=len(h);g=[0]*n
 for i,j in combinations(range(n),2):
  if not h[i]>>j&1:g[i]|=1<<j;g[j]|=1<<i
 return tuple(g)
def enum_colors(h,s,order):
 n=len(h);col=[-1]*n
 def rec(z,usedcnt):
  if z==n:
   yield tuple(col);return
  v=order[z];forbid=0
  for u in range(n):
   if col[u]>=0 and h[v]>>u&1:forbid|=1<<col[u]
  for c in range(min(usedcnt+1,s)):
   if not forbid>>c&1:
    col[v]=c
    yield from rec(z+1,max(usedcnt,c+1))
    col[v]=-1
 yield from rec(0,0)
def cover_exists(h,s,base,caps):
 # accept terminal excess base-12/base-13; prune above base-12
 n=len(h);g=comp(h);maxex=base-12;targets={base-12,base-13};stats=Counter()
 order=sorted(range(n),key=lambda x:(-h[x].bit_count(),x))
 for color in enum_colors(h,s,order):
  stats['colorings']+=1
  D=sorted((i,j) for i,j in combinations(range(n),2) if (g[i]>>j&1) and color[i]!=color[j])
  groups=set()
  for r in range(2,s+1):
   for t in combinations(range(n),r):
    if len({color[x] for x in t})!=r:continue
    if all((g[a]>>b&1) and color[a]!=color[b] for a,b in combinations(t,2)):
     groups.add(tuple(t))
  # only groups whose edges are direct; same condition already, but ensure all pair edges in D
  groups=sorted(groups)
  edgegroups={e:[] for e in D}
  for gi,gp in enumerate(groups):
   for e0 in combinations(sorted(gp),2):
    e=tuple(sorted(e0))
    if e in edgegroups:edgegroups[e].append(gi)
  mem=[0]*n;covered=set()
  def rec(excess):
   stats['nodes']+=1
   if excess>maxex:
    stats['excessprune']+=1;return False
   if len(covered)==len(D):
    if excess in targets:
     stats['success']+=1;return True
    stats['lowleaf']+=1;return False
   best=None
   for e in D:
    if e in covered:continue
    av=[]
    for gi in edgegroups[e]:
     gp=groups[gi]
     if any(mem[x]>=caps[x] for x in gp):continue
     if any(tuple(sorted(z)) in covered for z in combinations(gp,2)):continue
     av.append(gi)
    if not av:
     stats['dead']+=1;return False
    if best is None or len(av)<len(best):best=av
   for gi in sorted(best):
    gp=groups[gi]
    for x in gp:mem[x]+=1
    new=[]
    for z0 in combinations(sorted(gp),2):
     z=tuple(sorted(z0))
     if z not in covered:covered.add(z);new.append(z)
    if rec(excess+len(gp)-1):return True
    for z in new:covered.remove(z)
    for x in gp:mem[x]-=1
   return False
  if rec(0):return True,stats
 return False,stats

def scan_row(args):
 idx,line,layer=args;h=dec(line)
 if layer=='alltriple':return idx,line,layer,*cover_exists(h,3,21,[2]*9)
 if layer=='resquad':return idx,line,layer,*cover_exists(h,4,22,[2]*9)
 if layer=='factorquad':
  stot=Counter()
  for q in range(9):
   caps=[3 if x==q else 2 for x in range(9)]
   ok,st=cover_exists(h,3,22,caps);stot.update(st)
   if ok:return idx,line,layer,True,stot
  return idx,line,layer,False,stot
 raise ValueError(layer)

def main():
 lines=[x.strip() for x in open('/home/ubuntu/attachments/1f6713a4-eb7b-43fd-9398-ef17ca1565b0/g9_exact5_generated.graph6') if x.strip()]
 jobs=[(i,l,layer) for layer in ['alltriple','factorquad','resquad'] for i,l in enumerate(lines)]
 t=time.time()
 with Pool(8) as p:res=p.map(scan_row,jobs,chunksize=4)
 out={layer:[] for layer in ['alltriple','factorquad','resquad']};stats={layer:Counter() for layer in out}
 for idx,line,layer,ok,st in res:
  stats[layer].update(st)
  if ok:out[layer].append((idx,line))
 print('time',round(time.time()-t,2))
 for layer in out:print(layer,'count',len(out[layer]),'indices',[x[0] for x in out[layer]],'stats',stats[layer])
 pickle.dump({'out':out,'stats':stats},open('/tmp/order9_independent_scan.pkl','wb'))
if __name__=='__main__':main()
