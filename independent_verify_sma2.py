# Independent SMA2 verifier, written from the published format/spec rather than reused decode logic.
import sys,hashlib
NV=13
class Bits:
 def __init__(self,b):self.b=b;self.p=0
 def get(self,n):
  x=0
  for i in range(n):
   x|=((self.b[self.p//8]>>(self.p%8))&1)<<i;self.p+=1
  return x
def vertices(m):return [v for v in range(NV) if m>>v&1]
def parse_rows():
 rows=[]
 for d in range(6,12):
  for line in open(f'/home/ubuntu/chrom6_biglines_d{d}.txt'):
   z=line.split();rows.append((d,list(map(int,z[2:2+int(z[0])]))))
 return rows
def uncovered(ms):
 cov=set()
 for m in ms:
  vs=vertices(m)
  for i,a in enumerate(vs):
   for b in vs[i+1:]:cov.add((a,b))
 return [(a,b) for a in range(NV) for b in range(a+1,NV) if (a,b) not in cov],cov
def main(path):
 rows=parse_rows();raw=open(path,'rb').read()
 assert raw[:4]==b'SMA2'
 cnt=int.from_bytes(raw[4:8],'little');br=Bits(raw[8:]);bad=[];edges=0
 stats={'rows':0,'k6':0,'k7':0}
 for ri,(dep,ms) in enumerate(rows):
  k=6+br.get(1);cols=[br.get(3) for _ in ms];ne=br.get(5)
  res,cov=uncovered(ms);chosen=[]
  for _ in range(ne):
   ei=br.get(6);c=br.get(3);chosen.append((ei,c))
  err=[]
  if len(cols)!=len(ms):err.append('colcount')
  if any(c<0 or c>=k for c in cols):err.append('blockcolorrange')
  for i in range(len(ms)):
   for j in range(i+1,len(ms)):
    if ms[i]&ms[j] and cols[i]==cols[j]:err.append('notproper')
  color_support=[set() for _ in range(k)]
  for m,c in zip(ms,cols):color_support[c].update(vertices(m))
  used=set();hit=[0]*NV;touch=[set() for _ in range(k)]
  initial=[0]*NV
  for a,b in res:initial[a]+=1;initial[b]+=1
  for ei,c in chosen:
   if ei>=len(res):err.append('edgeindex');continue
   if c>=k:err.append('edgecolorrange');continue
   a,b=res[ei]
   if (a,b) in cov:err.append('covered')
   if (a,b) in used:err.append('edge重复')
   used.add((a,b))
   if a in color_support[c] or b in color_support[c]:err.append('avoidance')
   if a in touch[c] or b in touch[c]:err.append('notmatching')
   touch[c].add(a);touch[c].add(b);hit[a]+=1;hit[b]+=1;edges+=1
  for v in range(NV):
   if initial[v]-hit[v]>12-k:err.append('residual')
  stats['rows']+=1;stats['k6' if k==6 else 'k7']+=1
  if err:bad.append((ri,sorted(set(err))))
 print('rows',len(rows),'count',cnt,'bad',len(bad),'edges',edges,'bitpos',br.p,'trailing',(len(raw)-8)*8-br.p,'stats',stats,'sha256',hashlib.sha256(raw).hexdigest())
 if bad:print('firstbad',bad[0])
 return len(bad)
if __name__=='__main__':sys.exit(1 if main(sys.argv[1]) else 0)
