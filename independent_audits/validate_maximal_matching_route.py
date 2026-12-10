from collections import Counter
bad=[];mh=Counter();colorused=Counter();rows=0
for line in open('/home/ubuntu/attachments/4bf141e0-d38a-4cab-94a4-040070c3fc31/r2exact5_rows.txt'):
 a,b=line.strip().split('|');aa=a.split();ms=list(map(int,aa[2:]));lc=list(map(int,b.split()))
 covered=set();vcolors=[set() for _ in range(13)];inc=[0]*13
 proper=True
 for m,c in zip(ms,lc):
  vs=[v for v in range(13) if m>>v&1]
  for v in vs:vcolors[v].add(c);inc[v]+=1
  for ii,x in enumerate(vs):
   for y in vs[ii+1:]:
    if x>y:x,y=y,x
    covered.add((x,y))
 # properness of input large coloring
 for i in range(len(ms)):
  for j in range(i+1,len(ms)):
   if ms[i]&ms[j] and lc[i]==lc[j]:proper=False
 if not proper:bad.append((rows,'largeproper'));rows+=1;continue
 edges=[(i,j) for j in range(13) for i in range(j) if (i,j) not in covered]
 eset=set(edges);deg=[0]*13;adj=[set() for _ in range(13)]
 for i,j in edges:deg[i]+=1;deg[j]+=1;adj[i].add(j);adj[j].add(i)
 X=[v for v in range(13) if deg[v]==8]
 # check structural premise: deg8 exactly incidence2 and exactly two incident colors
 if any(inc[v]!=2 or len(vcolors[v])!=2 for v in X):bad.append((rows,'deg8structure'));rows+=1;continue
 # deterministic greedy maximal matching on H
 rem=set(X);M=[]
 for v in X:
  if v not in rem:continue
  ns=sorted(u for u in adj[v] if u in rem and u!=v)
  if ns:
   u=ns[0];M.append((v,u));rem.remove(v);rem.remove(u)
 # maximal
 for v in rem:
  if any(u in rem and u!=v for u in adj[v]):bad.append((rows,'notmax'))
 # choose a color absent from both endpoints; validate edge uncovered
 sel=[];cf=0
 for u,v in M:
  av=set(range(5))-vcolors[u]-vcolors[v]
  if not av:cf+=1;continue
  c=min(av);sel.append((u,v,c));colorused[c]+=1
 if cf:bad.append((rows,'colorfail',cf));rows+=1;continue
 # validate production low matching semantics and Fournier
 if any((min(u,v),max(u,v)) not in eset for u,v,c in sel):bad.append((rows,'notpair'));rows+=1;continue
 # low color matching/no endpoint intersection automatically M, but check avoidance against blocks
 avoidok=True
 for u,v,c in sel:
  e=(min(u,v),max(u,v))
  for m,bc in zip(ms,lc):
   if bc==c and ((m>>u)&1 or (m>>v)&1):avoidok=False
 if not avoidok:bad.append((rows,'avoid'));rows+=1;continue
 hit=set()
 for u,v,c in sel:hit.add(u);hit.add(v)
 rd=deg[:]
 for u,v,c in sel:rd[u]-=1;rd[v]-=1
 if max(rd)>8:bad.append((rows,'deg'));rows+=1;continue
 crit=[v for v in X if v not in hit]
 # unmatched vertices independent in H => no pair edge among crit
 if any((min(u,v),max(u,v)) in eset for ii,u in enumerate(crit) for v in crit[ii+1:]):bad.append((rows,'critedge'))
 mh[len(M)]+=1
 rows+=1
print('rows',rows,'bad',len(bad),bad[:5])
print('matching hist',mh,'colorused',colorused)
