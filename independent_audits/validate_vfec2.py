import struct,itertools,sys,time

def verts(m,p):return tuple(x for x in range(p) if m>>x&1)
def degs_masks(ms,p):
 d=[0]*p
 for m in ms:
  for x in verts(m,p):d[x]+=1
 return d
def sig2_masks(ms,p):
 dg=degs_masks(ms,p);inc=[[] for _ in range(p)];vv=[verts(m,p) for m in ms]
 for i,m in enumerate(ms):
  for x in vv[i]:inc[x].append(i)
 vsig=[]
 for x in range(p):
  arr=[]
  for ei in inc[x]:
   others=[y for y in vv[ei] if y!=x]
   arr.append(tuple(sorted((dg[y] for y in others),reverse=True)))
  vsig.append((dg[x],tuple(sorted(arr,reverse=True))))
 return [tuple(sorted((vsig[x] for x in vv[i]),reverse=True)) for i in range(len(ms))]
def mapmask(m,pi):
 out=0
 for x in range(len(pi)):
  if m>>x&1:out|=1<<pi[x]
 return out
def valid_extensions(ms,p,k,K):
 deg=degs_masks(ms,p);out=[]
 for T in itertools.combinations(range(p),3):
  tm=(1<<T[0])|(1<<T[1])|(1<<T[2])
  if any((tm&u).bit_count()>1 for u in ms):continue
  nd=deg[:];nd[T[0]]+=1;nd[T[1]]+=1;nd[T[2]]+=1
  rem=K-k-1
  if any(2-d>rem for d in nd) or sum(max(0,2-d) for d in nd)>3*rem:continue
  nsig=sig2_masks(list(ms)+[tm],p)
  if nsig[-1]==max(nsig):out.append(tm)
 return out
def validate(fn):
 t=time.time();data=open(fn,'rb').read();pos=0
 def take(n):
  nonlocal pos
  r=data[pos:pos+n];pos+=n
  if len(r)!=n:raise ValueError('eof')
  return r
 def u8():return take(1)[0]
 def u16():return struct.unpack('<H',take(2))[0]
 def u32():return struct.unpack('<I',take(4))[0]
 if take(8)!=b'VFEC0002':raise ValueError('magic')
 p=u8();K=u8();ns=u32();nt=u32();pb=(p+1)//2
 states=[]
 for i in range(ns):
  k=u8();ms=tuple(sorted(u16() for _ in range(k)))
  if any(m.bit_count()!=3 or m>=(1<<p) for m in ms):raise ValueError(('bad mask',i))
  if len(set(ms))!=k:raise ValueError(('duplicate line',i))
  for a in range(k):
   for b in range(a+1,k):
    if (ms[a]&ms[b]).bit_count()>1:raise ValueError(('nonlinear',i))
  states.append(ms)
 levels=[len(x) for x in states]
 if not states or states[0]!=():raise ValueError('missing root')
 if any(levels[i]>levels[i+1] for i in range(ns-1)):raise ValueError('bad level order')
 if len(set(states))!=ns:raise ValueError('duplicate state')
 reach=[False]*ns;reach[0]=True;trseen=0;terminal=0
 for i,ms in enumerate(states):
  k=len(ms);cnt=u16();valid=valid_extensions(ms,p,k,K) if k<K else []
  if cnt!=len(valid):raise ValueError(('count mismatch',i,k,cnt,len(valid)))
  deg=degs_masks(ms,p)
  for tm in valid:
   ci=u32();raw=take(pb);pi=[]
   for by in raw:pi.extend((by&15,by>>4))
   pi=pi[:p]
   if sorted(pi)!=list(range(p)):raise ValueError(('bad perm',i))
   if ci>=ns or levels[ci]!=k+1:raise ValueError(('bad child',i,ci))
   src={mapmask(m,pi) for m in ms};src.add(mapmask(tm,pi))
   if src!=set(states[ci]):raise ValueError(('iso mismatch',i,tm,ci))
   reach[ci]=True;trseen+=1
  if k==K:
   if cnt!=0:raise ValueError(('terminal trans',i))
   if any(d<2 for d in deg):raise ValueError(('terminal nonleafless',i))
   terminal+=1
 if pos!=len(data):raise ValueError(('trailing',len(data)-pos))
 if trseen!=nt:raise ValueError(('transition count',trseen,nt))
 un=sum(not x for x in reach)
 print(fn,{'p':p,'K':K,'states':ns,'transitions':nt,'terminal':terminal,'unreached':un,'seconds':round(time.time()-t,2)})
if __name__=='__main__':
 for fn in sys.argv[1:]:validate(fn)
