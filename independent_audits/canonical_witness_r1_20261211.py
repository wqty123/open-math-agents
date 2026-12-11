# Canonical colored witness construction for depth11 q3 branches.
# Witnesses are constructive and independently verifiable: large coloring, selected pair edges, edge colors.
exec(open('/home/ubuntu/test_exact_lowleaf500.py').read().split('cnt=ok=0')[0])
import random,itertools

def rand_colorings(bs,limit=30,tries=300,seed=0):
 rng=random.Random(seed);out=[];seen=set()
 # include deterministic lex first
 c0=color5(bs)
 if c0 is not None:
  tup=tuple(c0[i] for i in range(len(bs)));out.append(c0);seen.add(tup)
 for z in range(tries):
  order=list(range(len(bs)));rng.shuffle(order)
  order.sort(key=lambda i:-len(bs[i])+rng.random()*1.5)
  a={}
  def bt(pos):
   if pos==len(order):return True
   i=order[pos];used={a[j] for j in a if bs[i]&bs[j]}
   opts=[c for c in range(5) if c not in used];rng.shuffle(opts)
   for c in opts:
    a[i]=c
    if bt(pos+1):return True
    del a[i]
   return False
  if bt(0):
   tup=tuple(a[i] for i in range(len(bs)))
   if tup not in seen:
    seen.add(tup);out.append(a)
    if len(out)>=limit:break
 return out

def forbidding(bs,col):
 forb=[set() for _ in range(13)]
 for bi,bl in enumerate(bs):
  for x in bl:forb[x].add(col[bi])
 return forb

def avail(forb,u,v):return set(range(5))-forb[u]-forb[v]

def edge_color_backtrack(groups,lists):
 # groups are edge-index cliques at vertices; edge adjacency is union of cliques
 n=len(lists);adj=[set() for _ in range(n)]
 for g in groups:
  for x in g:
   adj[x].update(g-{x})
 order=sorted(range(n),key=lambda i:len(lists[i]));ass=[None]*n
 def rec(pos):
  if pos==n:return list(ass)
  e=order[pos]
  for c in sorted(lists[e]):
   if all(ass[x]!=c for x in adj[e] if ass[x] is not None):
    ass[e]=c
    z=rec(pos+1)
    if z is not None:return z
    ass[e]=None
  return None
 return rec(0)

def triangle_edge_coloring(A,leaf,coreedges,forb):
 # coreedges canonical ordered pairs list [(a0,a1),(a1,a2),(a2,a0)]
 # edge indices 0,1,2 core; 3,4,5 leaves at A0,A1,A2
 lists=[]
 for u,v in coreedges:lists.append(avail(forb,u,v))
 for a,x in zip(A,leaf):lists.append(avail(forb,a,x))
 groups=[]
 for i,a in enumerate(A):
  incident=[]
  for ei,(u,v) in enumerate(coreedges):
   if a in (u,v):incident.append(ei)
  incident.append(3+i);groups.append(set(incident))
 ass=edge_color_backtrack(groups,lists)
 if ass is None:return None
 return ass,lists,groups

def tree_edge_coloring(Acenterend,leafslots,forb):
 # Acenterend=(endpoint0,center,endpoint1), leafslots positions [ep0,ep0,center,ep1,ep1]
 ep0,cen,ep1=Acenterend
 coreedges=[(ep0,cen),(cen,ep1)]
 lists=[avail(forb,u,v) for u,v in coreedges]
 for a,x in zip([ep0,ep0,cen,ep1,ep1],leafslots):lists.append(avail(forb,a,x))
 groups=[{0,2,3},{0,1,4},{1,5,6}]
 ass=edge_color_backtrack(groups,lists)
 if ass is None:return None
 return ass,lists,groups

def witness_triangle(bs,adj,rep,A,forb):
 B=sorted(v for v in range(13) if rep[v]==2);L=sorted(v for v in range(13) if rep[v]>2)
 # canonical A order arbitrary triangle orientation
 if len(B)==5:
  # h8: exactly 3 B leaves, remaining 2 paired internally
  for leaves in itertools.combinations(B,3):
   rest=[b for b in B if b not in leaves]
   if rest[1] not in adj[rest[0]]:continue
   for assA in itertools.permutations(A,3):
    if not all(a in adj[b] for a,b in zip(assA,leaves)):continue
    # leaf array aligned with canonical A order; permute leaves according to assA
    leaf=[None]*3
    for b,a in zip(leaves,assA):leaf[A.index(a)]=b
    if any(x is None for x in leaf):continue
    coreedges=[(A[0],A[1]),(A[1],A[2]),(A[2],A[0])]
    col=triangle_edge_coloring(A,leaf,coreedges,forb)
    if col:
     return {'branch':'triangle-h8','core':coreedges,'leaves':list(zip(A,leaf)),'internal':[tuple(rest)],'internalcolors':[sorted(avail(forb,*rest))[0]],'edgecolors':col[0],'leafwidths':[len(avail(forb,a,x)) for a,x in zip(A,leaf)]}
 elif len(B)==4:
  # h7: 2 B leaves + width2 low filler + remaining BB internal
  for bb in itertools.combinations(B,2):
   if bb[1] not in adj[bb[0]]:continue
   leaves=[b for b in B if b not in bb]
   for assA in itertools.permutations(A,2):
    if not all(a in adj[b] for a,b in zip(assA,leaves)):continue
    rem=[a for a in A if a not in assA]
    if len(rem)!=1:continue
    a0=rem[0]
    for x in L:
     if x not in adj[a0] or len(avail(forb,a0,x))<2:continue
     leaf=[None]*3
     for b,a in zip(leaves,assA):leaf[A.index(a)]=b
     leaf[A.index(a0)]=x
     if any(z is None for z in leaf):continue
     coreedges=[(A[0],A[1]),(A[1],A[2]),(A[2],A[0])]
     col=triangle_edge_coloring(A,leaf,coreedges,forb)
     if col:
      return {'branch':'triangle-h7','core':coreedges,'leaves':list(zip(A,leaf)),'internal':[tuple(bb)],'internalcolors':[sorted(avail(forb,*bb))[0]],'edgecolors':col[0],'leafwidths':[len(avail(forb,a,x)) for a,x in zip(A,leaf)]}
 return None

def witness_adj2(bs,adj,rep,A,forb):
 aa=[e for e in itertools.combinations(A,2) if e[1] in adj[e[0]]]
 if len(aa)!=2:return None
 cen=None
 for v in A:
  if sum(v in e for e in aa)==2:cen=v
 endpoints=[v for v in A if v!=cen]
 ep0,ep1=endpoints
 B=sorted(v for v in range(13) if rep[v]==2);L=sorted(v for v in range(13) if rep[v]>2)
 slots=[ep0,ep0,cen,ep1,ep1]
 cand=[]
 for a in slots:cand.append([x for x in B+L if x in adj[a] and len(avail(forb,a,x))>=2])
 def rec(i,used,ass):
  if i==5:
   if not all(b in used for b in B):return None
   if not any(len(avail(forb,slots[j],ass[j]))>=3 for j in (0,1,3,4)):return None
   return list(ass)
  for x in cand[i]:
   if x in used:continue
   if rep[x]>2 and len(B)==5:continue
   z=rec(i+1,used|{x},ass+[x])
   if z is not None:return z
  return None
 ass=rec(0,set(),[])
 if ass is None:return None
 col=tree_edge_coloring((ep0,cen,ep1),ass,forb)
 if col:
  return {'branch':'adj2-tree','core':[(ep0,cen),(cen,ep1)],'leaves':list(zip(slots,ass)),'internal':[],'internalcolors':[],'edgecolors':col[0],'leafwidths':[len(avail(forb,a,x)) for a,x in zip(slots,ass)]}
 return None

def find_witness(bs,adj,rep,A,branch,limit=30):
 aa=[e for e in itertools.combinations(A,2) if e[1] in adj[e[0]]]
 for ci,col in enumerate(rand_colorings(bs,limit=limit,seed=11)):
  forb=forbidding(bs,col)
  if len(aa)==3:w=witness_triangle(bs,adj,rep,A,forb)
  elif len(aa)==2:w=witness_adj2(bs,adj,rep,A,forb)
  else:w=None
  if w:
   w['colorindex']=ci;w['largecoloring']=[col[i] for i in range(len(bs))]
   return w
 return None


def verify_witness(bs,rep,adj,A,w):
 # verify proper large coloring
 col={i:c for i,c in enumerate(w['largecoloring'])}
 for i in range(len(bs)):
  for j in range(i+1,len(bs)):
   if set(bs[i])&set(bs[j]) and col[i]==col[j]:return False,'largecolor'
 forb=forbidding(bs,col)
 # reconstruct colored pair edges
 edges=[]
 core=w['core'];ecs=w['edgecolors']
 if w['branch'].startswith('triangle'):
  edges += list(zip(core,ecs[:3]))
  edges += [(tuple(e),c) for e,c in zip(w['leaves'],ecs[3:])]
 elif w['branch']=='adj2-tree':
  edges += list(zip(core,ecs[:2]))
  edges += [(tuple(e),c) for e,c in zip(w['leaves'],ecs[2:])]
 else:return False,'branch'
 edges += [(tuple(e),c) for e,c in zip(w['internal'],w['internalcolors'])]
 # selected edges pair-adjacent, unique vertices except intended AA/core sharing and hub leaf sharing are proper by distinct colors
 deg=[0]*13
 for (u,v),c in edges:
  if v not in adj[u]:return False,('nonpair',u,v)
  if c in forb[u] or c in forb[v]:return False,('forbidden',u,v,c)
  deg[u]+=1;deg[v]+=1
 # exact degree demands
 for v in range(13):
  want=3 if rep[v]==1 and v in A else (1 if rep[v]==2 else 0)
  if rep[v]>2:
   if deg[v]>1:return False,('degree',v,deg[v],1)
  elif deg[v]!=want:return False,('degree',v,deg[v],want)
 # proper coloring at every vertex
 for v in range(13):
  cs=[c for (u,x),c in edges if u==v or x==v]
  if len(cs)!=len(set(cs)):return False,('repeatcolor',v,cs)
 return True,'ok'

def cycle_edge_coloring(A,leaf,coreedges,forb):
 q=len(A)
 lists=[avail(forb,u,v) for u,v in coreedges]+[avail(forb,a,x) for a,x in zip(A,leaf)]
 groups=[]
 for i,a in enumerate(A):
  incident=[]
  for ei,(u,v) in enumerate(coreedges):
   if a in (u,v):incident.append(ei)
  incident.append(q+i);groups.append(set(incident))
 ass=edge_color_backtrack(groups,lists)
 if ass is None:return None
 return ass,lists,groups

def witness_q4(bs,adj,rep,A,forb):
 if len(A)!=4:return None
 B=sorted(v for v in range(13) if rep[v]==2);L=sorted(v for v in range(13) if rep[v]>2)
 for perm in itertools.permutations(A):
  if not all(perm[(i+1)%4] in adj[perm[i]] for i in range(4)):continue
  pos={a:i for i,a in enumerate(perm)}
  # assign every B injectively to A slots
  for assA in itertools.permutations(A,len(B)):
   if not all(a in adj[b] for a,b in zip(B,assA)):continue
   free=[a for a in A if a not in assA]
   lowchoices=[()]
   if free:
    if len(free)!=1:continue
    a0=free[0]
    lowchoices=[(x,) for x in L if x in adj[a0] and len(avail(forb,a0,x))>=1]
   for lc in lowchoices:
    leaf=[None]*4
    for b,a in zip(B,assA):leaf[pos[a]]=b
    if free:leaf[pos[free[0]]]=lc[0]
    if any(x is None for x in leaf):continue
    coreedges=[(perm[i],perm[(i+1)%4]) for i in range(4)]
    col=cycle_edge_coloring(list(perm),leaf,coreedges,forb)
    if col:
     return {'branch':'q4-c4','Aorder':list(perm),'core':coreedges,'leaves':list(zip(perm,leaf)),'internal':[],'internalcolors':[],'edgecolors':col[0],'leafwidths':[len(avail(forb,a,x)) for a,x in zip(perm,leaf)]}
 return None

def verify_cycle_witness(bs,rep,adj,w):
 col={i:c for i,c in enumerate(w['largecoloring'])}
 for i in range(len(bs)):
  for j in range(i+1,len(bs)):
   if set(bs[i])&set(bs[j]) and col[i]==col[j]:return False,'largecolor'
 forb=forbidding(bs,col);q=len(w['Aorder'])
 edges=list(zip(w['core'],w['edgecolors'][:q]))+[(tuple(e),c) for e,c in zip(w['leaves'],w['edgecolors'][q:])]
 deg=[0]*13
 for (u,v),c in edges:
  if v not in adj[u]:return False,('nonpair',u,v)
  if c in forb[u] or c in forb[v]:return False,('forbidden',u,v,c)
  deg[u]+=1;deg[v]+=1
 for v in range(13):
  if rep[v]==1:
   if deg[v]!=(3 if v in w['Aorder'] else 0):return False,('degree',v,deg[v])
  elif rep[v]==2:
   if deg[v]!=1:return False,('degree',v,deg[v])
  elif deg[v]>1:return False,('degree',v,deg[v])
 for v in range(13):
  cs=[c for (u,x),c in edges if u==v or x==v]
  if len(cs)!=len(set(cs)):return False,('repeatcolor',v,cs)
 return True,'ok'

def find_q4_witness(bs,adj,rep,A,limit=10):
 for ci,col in enumerate(rand_colorings(bs,limit=limit,seed=17)):
  forb=forbidding(bs,col);w=witness_q4(bs,adj,rep,A,forb)
  if w:
   w['colorindex']=ci;w['largecoloring']=[col[i] for i in range(len(bs))]
   return w
 return None
