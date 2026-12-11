import struct,itertools,sys,time,collections

def popcount(x):return x.bit_count()
def mapmask(m,pi):
 out=0
 bit=1
 for x in range(len(pi)):
  if m&(1<<x):out|=1<<pi[x]
 return out

def validate(fn,verbose=True):
 t=time.time();data=open(fn,'rb').read();pos=0
 def take(n):
  nonlocal pos
  r=data[pos:pos+n];pos+=n
  if len(r)!=n:raise ValueError('eof')
  return r
 def u8():return take(1)[0]
 def u16():return struct.unpack('<H',take(2))[0]
 def u32():return struct.unpack('<I',take(4))[0]
 if take(8)!=b'VFEC0001':raise ValueError('bad magic')
 p=u8();K=u8();ns=u32();nt=u32();pb=(p+1)//2
 states=[]
 for i in range(ns):
  k=u8();ms=tuple(sorted(u16() for _ in range(k)))
  if len(set(ms))!=len(ms):raise ValueError(('duplicate big line in state',i))
  if any(m.bit_count()!=3 or m>=(1<<p) for m in ms):raise ValueError(('bad triple mask',i))
  for ii in range(len(ms)):
   for jj in range(ii+1,len(ms)):
    if (ms[ii]&ms[jj]).bit_count()>1:raise ValueError(('nonlinear state',i))
  states.append(ms)
 if len({tuple(x) for x in states})!=ns:raise ValueError('duplicate state row')
 levels=[len(x) for x in states]
 if not states or states[0]!=():raise ValueError('missing empty root state')
 if any(levels[i]>levels[i+1] for i in range(ns-1)):raise ValueError('states not ordered by level')
 combs=list(itertools.combinations(range(p),3))
 tmasks=[sum(1<<x for x in T) for T in combs]
 termleafless=0;reach=[False]*ns;reach[0]=True;trseen=0;stats=collections.Counter()
 for i,ms in enumerate(states):
  k=len(ms);cnt=u16()
  deg=[0]*p
  for m in ms:
   for x in range(p):
    if m>>x&1:deg[x]+=1
  valid=[]
  if k<K:
   rembase=K-k-1
   for tm in tmasks:
    if all((tm&u).bit_count()<=1 for u in ms):
     nd=deg[:]
     for x in range(p):
      if tm>>x&1:nd[x]+=1
     if all(2-d<=rembase for d in nd) and sum(max(0,2-d) for d in nd)<=3*rembase:
      valid.append(tm)
  if cnt!=len(valid):raise ValueError(('transition count mismatch',i,k,cnt,len(valid)))
  for tm in valid:
   ci=u16();pbts=take(pb)
   pi=[]
   for by in pbts:pi.extend((by&15,by>>4))
   pi=pi[:p]
   if sorted(pi)!=list(range(p)):raise ValueError(('bad permutation',i))
   if ci>=ns or levels[ci]!=k+1:raise ValueError(('bad child level',i,ci))
   src={mapmask(m,pi) for m in ms};src.add(mapmask(tm,pi))
   if src!=set(states[ci]):raise ValueError(('isomorphism mismatch',i,tm,ci))
   reach[ci]=True;trseen+=1
  if k==K:
   if cnt!=0:raise ValueError(('terminal transitions',i))
   if any(d<2 for d in deg):raise ValueError(('terminal not leafless',i))
   termleafless+=1
 if pos!=len(data):raise ValueError(('trailing bytes',len(data)-pos))
 if trseen!=nt:raise ValueError(('transition total mismatch',trseen,nt))
 unreached=sum(not x for x in reach)
 res={'p':p,'K':K,'states':ns,'transitions':nt,'terminal':termleafless,'unreached':unreached,'seconds':round(time.time()-t,2)}
 if verbose:print(fn,res)
 return res
if __name__=='__main__':
 for fn in sys.argv[1:]:validate(fn)
