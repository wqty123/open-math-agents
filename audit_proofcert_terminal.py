import sys,collections
NV=13
def costof(s):return 2 if s==3 else 5 if s==4 else 9
def pbset(mask):return {(a,b) for a in range(NV) if mask>>a&1 for b in range(a+1,NV) if mask>>b&1}
class BR:
 def __init__(self,data):self.data=data;self.pos=0
 def get(self,n):
  x=0
  for _ in range(n):x=(x<<1)|((self.data[self.pos//8]>>(7-self.pos%8))&1);self.pos+=1
  return x
def fall(n,r):
 z=1
 for i in range(r):z*=n-i
 return z
def perm_unrank(r):
 rem=list(range(13));out=[]
 for i in range(13):
  w=fall(13-i-1,13-i-1);q,r=divmod(r,w);out.append(rem[q]);rem.pop(q)
 return tuple(out)
def image(mask,p):
 z=0
 for v in range(NV):
  if mask>>v&1:z|=1<<p[v]
 return z
def load_static(base='/tmp/proofcert'):
 cores=[]
 for line in open(base+'/reconstructed_clique6_cores.txt'):
  p=line.split();cores.append(list(map(int,p[2:])))
 ccost=[];cused=[];cand=[];pos=[];cpb=[];csz=[]
 for core in cores:
  cost=sum(costof(x.bit_count()) for x in core);used=set().union(*(pbset(x) for x in core))
  ccost.append(cost);cused.append(used);ca=[];cp=[];cs=[]
  for mask in range(1<<NV):
   z=mask.bit_count()
   if z<3 or z>5 or cost+costof(z)>23:continue
   q=pbset(mask)
   if used.isdisjoint(q):ca.append(mask);cp.append(q);cs.append(z)
  cand.append(ca);pos.append({m:i for i,m in enumerate(ca)});cpb.append(cp);csz.append(cs)
 return cores,ccost,cand,pos,cpb,csz
def loadperms(path='/tmp/r2h2handoff/rr10000_v1.perms'):
 lines=open(path).read().splitlines()[1:]
 return [tuple(map(int,x.split())) for x in lines if x.strip()]
def solve_sdr(forb,m):
 # exact recursive Kuhn, colors 0..12, forbidden masks; returns assignment or None
 ava=[((~forb[i])&8191,i) for i in range(m)]
 order=sorted(range(m),key=lambda i:bin((~forb[i])&8191).count('1'))
 match=[-1]*13;assign=[-1]*m
 def dfs(b,seen):
  av=(~forb[b])&8191
  while av:
   bit=av&-av;av-=bit;c=bit.bit_length()-1
   if c in seen:continue
   seen.add(c)
   if match[c]<0 or dfs(match[c],seen):
    match[c]=b;assign[b]=c;return True
  return False
 for b in order:
  seen=set();av=(~forb[b])&8191;ok=False
  while av:
   bit=av&-av;av-=bit;c=bit.bit_length()-1
   if c in seen:continue
   seen.add(c)
   if match[c]<0 or dfs(match[c],seen):match[c]=b;assign[b]=c;ok=True;break
  if not ok:return None
 return assign

def audit_core(ci,base='/tmp/proofcert/proofcert'):
 cores,ccost,cand,pos,cpb,csz=load_static();plib=loadperms()
 path=f'{base}/core{ci}.satbin';br=BR(open(path,'rb').read())
 nn=br.get(32);cbits=br.get(8);np=br.get(16);ib=br.get(8)
 perms=[perm_unrank(br.get(33)) for _ in range(np)]
 nodes=[];nodeSet0=None
 def rd(t):
  nodes.append(t)
  if br.get(1):
   cnt=br.get(7)
   for _ in range(cnt):
    idx=br.get(cbits);rd(t+(idx,))
 rd(())
 nodeSet0=set(nodes)
 # skip saturation witness bits by replaying, as verifier does
 for tup in nodes:
  if len(tup)>=5:continue
  used=set()
  # reconstruct pair used including core
  core=cores[ci];used=set().union(*(pbset(x) for x in core));cost=ccost[ci]
  for x in tup:used|=cpb[ci][x];cost+=costof(csz[ci][x])
  for a in range(len(cand[ci])):
   if a in tup:continue
   z=csz[ci][a]
   if cost+costof(z)>23 or not used.isdisjoint(cpb[ci][a]):continue
   child=tuple(sorted(tup+(a,)))
   if child not in nodeSet0:br.get(ib)
 supn=br.get(32);npi=br.get(16);pbits=br.get(8);pis=[br.get(13) for _ in range(npi)]
 nodeSet=set(nodes);stats=collections.Counter();bad=[]
 for ti,t in enumerate(nodes):
  sup=0
  for x in cores[ci]:sup|=x
  for x in t:sup|=cand[ci][x]
  if sup.bit_count()<12:continue
  blocks=cores[ci]+[cand[ci][x] for x in t];m=len(blocks);covered=set()
  for B in blocks:covered|=pbset(B)
  edges=[(a,b) for a in range(13) for b in range(a+1,13) if (a,b) not in covered]
  typ=br.get(1)
  if typ==0:
   li=br.get(pbits);stats['type0']+=1
   if li>=len(pis) or pis[li]>=len(plib):bad.append(('piindex',t,li));continue
   p=plib[pis[li]];forb=[0]*m
   for u,v in edges:
    c=(p[u]+p[v])%13;touch=(1<<u)|(1<<v)
    for bi,B in enumerate(blocks):
     if B&touch:forb[bi]|=1<<c
   ass=solve_sdr(forb,m)
   if ass is None:bad.append(('nosdr',t,pis[li]));continue
   # validate exact coloring semantics
   if len(set(ass[:m]))!=m or any(c<0 or c>=13 for c in ass[:m]):bad.append(('badassign',t));continue
   viol=False
   for u,v in edges:
    c=(p[u]+p[v])%13
    for bi,B in enumerate(blocks):
     if ass[bi]==c and ((B>>u)&1 or (B>>v)&1):viol=True
   if viol:bad.append(('badrrcolor',t));continue
   stats['sdr_ok']+=1
  else:
   vals=[br.get(4) for _ in range(m+len(edges))];stats['type1']+=1
   bc=vals[:m];ec=vals[m:]
   if len(set(bc))!=m or any(c>=13 for c in bc+ec):bad.append(('type1range',t));continue
   ok=True
   for u,v in edges:
    pass
   # edge order assumed lexicographic residual order; validate disjointness/properness under that order
   for (u,v),c in zip(edges,ec):
    for bi,B in enumerate(blocks):
     if bc[bi]==c and ((B>>u)&1 or (B>>v)&1):ok=False
   # proper pair colors at vertices
   inc=[set() for _ in range(13)]
   for (u,v),c in zip(edges,ec):
    if c in inc[u] or c in inc[v]:ok=False
    inc[u].add(c);inc[v].add(c)
   if not ok:bad.append(('type1badcolor',t))
   else:stats['type1_ok']+=1
 return {'core':ci,'stats':stats,'bad':bad[:3],'nbad':len(bad),'supportvalid':sum(1 for t in nodes if (lambda sup: sup.bit_count()>=12)(__import__('functools').reduce(int.__or__,cores[ci]+[cand[ci][x] for x in t],0)))}
if __name__=='__main__':
 for ci in range(15):print(audit_core(ci))
