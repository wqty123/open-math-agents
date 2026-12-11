# Construct and verify q1/q2 BB-canonical StrongLow witnesses.
exec(open('/home/ubuntu/test_exact_lowleaf500.py').read().split('cnt=ok=0')[0])

def matching_exists(verts,adj):
 verts=list(verts)
 if len(verts)%2:return False
 if not verts:return True
 v=verts[0]
 for u in verts[1:]:
  if u in adj[v] and matching_exists([x for x in verts if x not in (v,u)],adj):return True
 return False

def perfect_matching(verts,adj):
 verts=list(verts)
 if len(verts)%2:return None
 if not verts:return []
 v=verts[0]
 for u in verts[1:]:
  if u in adj[v]:
   z=perfect_matching([x for x in verts if x not in (v,u)],adj)
   if z is not None:return [(v,u)]+z
 return None

def edge_color_groups(lists,groups):
 n=len(lists);adjed=[set() for _ in range(n)]
 for g in groups:
  for x in g:adjed[x].update(g-{x})
 order=sorted(range(n),key=lambda i:len(lists[i]));ass=[None]*n
 def rec(pos):
  if pos==n:return list(ass)
  e=order[pos]
  for c in sorted(lists[e]):
   if all(ass[x]!=c for x in adjed[e] if ass[x] is not None):
    ass[e]=c;z=rec(pos+1)
    if z is not None:return z
    ass[e]=None
  return None
 return rec(0)

def color_core_leaf(A,slots,leafass,core,forb):
 lists=[]
 for u,v in core:lists.append(set(range(5))-forb[u]-forb[v])
 for a,x in zip(slots,leafass):lists.append(set(range(5))-forb[a]-forb[x])
 groups=[]
 for a in A:
  inc=[]
  for ei,(u,v) in enumerate(core):
   if a in (u,v):inc.append(ei)
  for j,aa in enumerate(slots):
   if aa==a:inc.append(len(core)+j)
  groups.append(set(inc))
 z=edge_color_groups(lists,groups)
 return z,lists

def solve_q12(adj,A,rep,forb):
 q=len(A);B=sorted(v for v in range(13) if rep[v]==2);L=sorted(v for v in range(13) if rep[v]>2);b=len(B)
 corechoices=[[]]
 if q==2:
  corechoices += [[e] for e in itertools.combinations(A,2) if e[1] in adj[e[0]]]
 corechoices=sorted(corechoices,key=len,reverse=True)
 for core in corechoices:
  s=3*q-2*len(core);lowcnt=(b-s)%2;kb=s-lowcnt
  if lowcnt not in (0,1) or kb<0 or kb>s or kb>b:continue
  slots=[]
  for a in A:
   degcore=sum(a in e for e in core)
   slots += [a]*(3-degcore)
  if len(slots)!=s:continue
  usedB=set();ass=[None]*s
  def check():
   rem=[x for x in B if x not in usedB]
   pm=perfect_matching(rem,adj)
   if pm is None:return None
   ce,lists=color_core_leaf(A,slots,ass,core,forb)
   if ce is None:return None
   internalcolors=[]
   for u,v in pm:
    av=set(range(5))-forb[u]-forb[v]
    if not av:return None
    internalcolors.append(min(av))
   return {'core':[tuple(e) for e in core],'slots':slots,'leaves':list(ass),'leafcolors':ce,'internal':pm,'internalcolors':internalcolors,'lowcnt':lowcnt}
  def rec(pos):
   if pos==kb:
    if lowcnt:
     a=slots[kb]
     for x in L:
      if x in adj[a] and len(set(range(5))-forb[a]-forb[x])>=1:
       ass[kb]=x;z=check()
       if z:return z
       ass[kb]=None
     return None
    return check()
   a=slots[pos]
   for x in B:
    if x in usedB or x not in adj[a]:continue
    usedB.add(x);ass[pos]=x
    z=rec(pos+1)
    if z:return z
    ass[pos]=None;usedB.remove(x)
   return None
  z=rec(0)
  if z:return z
 return None

def verify_q12(bs,adj,rep,A,forb,w):
 edges=[]
 nc=len(w['core'])
 edges += list(zip(w['core'],w['leafcolors'][:nc]))
 edges += list(zip(zip(w['slots'],w['leaves']),w['leafcolors'][nc:]))
 edges += list(zip(w['internal'],w['internalcolors']))
 deg=[0]*13
 for (u,v),c in edges:
  if v not in adj[u]:return False,('nonpair',u,v)
  if c in forb[u] or c in forb[v]:return False,('forbidden',u,v,c)
  deg[u]+=1;deg[v]+=1
 for v in range(13):
  if rep[v]==1:
   if deg[v]!=(3 if v in A else 0):return False,('deg',v,deg[v])
  elif rep[v]==2:
   if deg[v]!=1:return False,('deg',v,deg[v])
  elif deg[v]>1:return False,('lowdeg',v,deg[v])
 for v in range(13):
  cs=[c for (u,x),c in edges if u==v or x==v]
  if len(cs)!=len(set(cs)):return False,('repeatcolor',v,cs)
 return True,'ok'
