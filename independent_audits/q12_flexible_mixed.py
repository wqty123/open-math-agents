exec(open('/tmp/q12env.py').read())

def cover_mixed(remB,availv,adj,forb):
 remB=frozenset(remB);availv=frozenset(availv)
 if not remB:return []
 x=min(remB)
 for y in sorted(availv-{x}):
  if y not in adj[x]:continue
  av=avail(forb,x,y)
  if not av:continue
  nrb=set(remB);nrb.discard(x);nrb.discard(y)
  z=cover_mixed(nrb,availv-{x,y},adj,forb)
  if z is not None:return [(x,y,sorted(av)[0])]+z
 return None

def solve_q12_flexible(adj,A,rep,forb,maxlow=3):
 q=len(A);B=sorted(v for v in range(13) if rep[v]==2);L=sorted(v for v in range(13) if rep[v]>2);b=len(B)
 corechoices=[[]]
 if q==2:
  corechoices += [[e] for e in itertools.combinations(A,2) if e[1] in adj[e[0]]]
 corechoices=sorted(corechoices,key=len,reverse=True)
 best=None
 for core in corechoices:
  slots=[]
  for a in A:slots += [a]*(3-sum(a in e for e in core))
  s=len(slots)
  # prioritize few low fillers; all leaf occupants distinct
  for lowcnt in range(0,min(maxlow,s)+1):
   kb=s-lowcnt
   if kb>b:continue
   used=set();ass=[None]*s
   def check():
    ce,lists=color_core_leaf(A,slots,ass,core,forb)
    if ce is None:return None
    rem=[x for x in B if x not in used]
    availv=(set(range(13))-set(A))-used
    mat=cover_mixed(rem,availv,adj,forb)
    if mat is None:return None
    return {'core':[tuple(e) for e in core],'slots':slots,'leaves':list(ass),'leafcolors':ce,'internal':[(u,v) for u,v,c in mat],'internalcolors':[c for u,v,c in mat],'lowcnt':lowcnt}
   positions=list(range(s))
   # fill B slots first, then low slots
   def rec(pos):
    if pos==kb:
     # choose distinct low vertices for remaining slots
     def reclow(j):
      if j==s:return check()
      a=slots[j]
      for x in L:
       if x in used or x not in adj[a] or not avail(forb,a,x):continue
       used.add(x);ass[j]=x
       z=reclow(j+1)
       if z:return z
       ass[j]=None;used.remove(x)
      return None
     return reclow(kb)
    a=slots[pos]
    for x in B:
     if x in used or x not in adj[a]:continue
     used.add(x);ass[pos]=x
     z=rec(pos+1)
     if z:return z
     ass[pos]=None;used.remove(x)
    return None
   z=rec(0)
   if z:return z
 return None

# quick test bad rows and samples
badlist=[
('1,9',[7,25,42,84,194,176,770,1296,2066,6400,3584]),
('2,9',[7,25,224,289,42,577,1568,2177,52,4162,1344])]
for key,ms in badlist:
 sets,sup,rep,pd,adj=data(ms);A=[v for v in range(13) if rep.get(v)==1]
 col=color5(sets);forb=forbidding(sets,col)
 w=solve_q12_flexible(adj,A,rep,forb)
 print(key,'bad flexible',bool(w), 'lowcnt',w and w['lowcnt'],'internal',w and w['internal'])
 if w: print(' verify',verify_q12(sets,adj,rep,A,forb,w))
rows=json.load(open('/tmp/q12_rows.json'))
for key in ['1,7','1,8','1,9','1,10','2,7','2,8','2,9']:
 cnt={'ok':0,'fail':0}
 for ms in rows[key]:
  sets,sup,rep,pd,adj=data(ms);A=[v for v in range(13) if rep.get(v)==1]
  col=color5(sets);forb=forbidding(sets,col)
  w=solve_q12_flexible(adj,A,rep,forb)
  cnt['ok' if w and verify_q12(sets,adj,rep,A,forb,w)[0] else 'fail']+=1
 print(key,cnt)
