import collections

def bits(x):return [i for i in range(13) if x>>i&1]
def loadrows():
 rows=[]
 for d in [6,7,8,9,10,11]:
  for line in open(f'/tmp/chromenum/chrom6_biglines_d{d}.txt'):
   z=line.split();rows.append((d,list(map(int,z[2:]))))
 return rows
class BR:
 def __init__(self,b):self.b=b;self.pos=0
 def get(self,w):
  v=0
  for i in range(w):
   v|=((self.b[self.pos>>3]>>(self.pos&7))&1)<<i;self.pos+=1
  return v
class BW:
 def __init__(self):self.body=bytearray();self.bit=0;self.nb=0
 def put(self,x,w):
  self.bit|=x<<self.nb;self.nb+=w
  while self.nb>=8:self.body.append(self.bit&255);self.bit>>=8;self.nb-=8
 def finish(self):
  if self.nb:self.body.append(self.bit&255)
  return bytes(self.body)
def residual_edges(ms):
 covered=set()
 for x in ms:
  vs=bits(x)
  for i in range(len(vs)):
   for j in range(i+1,len(vs)):covered.add((vs[i],vs[j]))
 return [(a,b) for a in range(13) for b in range(a+1,13) if (a,b) not in covered]
def read_sma1(path='/tmp/strong_maf_witnesses.bin'):
 rows=loadrows();data=open(path,'rb').read();br=BR(data[8:]);out=[]
 for d,ms in rows:
  k=br.get(3);colors=[br.get(3) for _ in ms];ne=br.get(8);edges=[]
  for _ in range(ne):edges.append((br.get(4),br.get(4),br.get(3)))
  out.append((k,colors,edges))
 return rows,out
def write_sma2(rows,wit,path='/tmp/strong_maf_witnesses_sma2.bin'):
 bw=BW()
 for (d,ms),(k,col,edges) in zip(rows,wit):
  if k not in (6,7):raise Exception('k outside compact range')
  bw.put(k-6,1)
  for c in col:bw.put(c,3)
  if len(edges)>=32:raise Exception('edgecount overflow')
  bw.put(len(edges),5)
  res=residual_edges(ms);pos={e:i for i,e in enumerate(res)}
  if len(res)>64:raise Exception('too many residual edges')
  for a,b,c in edges:
   if (a,b) not in pos:raise Exception('edge not residual')
   bw.put(pos[(a,b)],6);bw.put(c,3)
 body=bw.finish();data=b'SMA2'+len(rows).to_bytes(4,'little')+body
 open(path,'wb').write(data);return len(data),len(body)*8

def verify_sma2(path='/tmp/strong_maf_witnesses_sma2.bin'):
 rows=loadrows();data=open(path,'rb').read();assert data[:4]==b'SMA2'
 cnt=int.from_bytes(data[4:8],'little');br=BR(data[8:]);bad=[];stats=collections.Counter();tot=0
 for ri,(d,ms) in enumerate(rows):
  k=6+br.get(1);colors=[br.get(3) for _ in ms];ne=br.get(5);ee=[]
  res=residual_edges(ms)
  for _ in range(ne):
   ei=br.get(6);c=br.get(3)
   ee.append((res[ei][0],res[ei][1],c) if ei<len(res) else (-1,-1,c))
  errs=[]
  if any(c>=k for c in colors) or any(c>=k for a,b,c in ee):
   errs.append('colorrange')
   bad.append((ri,sorted(set(errs))))
   continue
  for i in range(len(ms)):
   for j in range(i+1,len(ms)):
    if ms[i]&ms[j] and colors[i]==colors[j]:errs.append('nonproper')
  covered=set();sup=[set() for _ in range(k)]
  for x,c in zip(ms,colors):sup[c]|=set(bits(x))
  for x in ms:
   vs=bits(x)
   for i in range(len(vs)):
    for j in range(i+1,len(vs)):covered.add((vs[i],vs[j]))
  adj=[set() for _ in range(13)]
  for a in range(13):
   for b in range(a+1,13):
    if (a,b) not in covered:adj[a].add(b);adj[b].add(a)
  used=set();inc=[0]*13;ends=[set() for _ in range(k)]
  for a,b,c in ee:
   if not (0<=a<b<13) or c>=k:errs.append('badedge');continue
   if (a,b) in covered:errs.append('coverededge')
   if (a,b) in used:errs.append('repeatededge')
   used.add((a,b))
   if a in sup[c] or b in sup[c]:errs.append('supportavoid')
   if a in ends[c] or b in ends[c]:errs.append('matching')
   ends[c].add(a);ends[c].add(b);inc[a]+=1;inc[b]+=1
  if any(len(adj[v])-inc[v]>12-k for v in range(13)):errs.append('residual')
  stats[(k,ne)]+=1;tot+=ne
  if errs:bad.append((ri,sorted(set(errs))))
 print('rows',len(rows),'count',cnt,'bad',len(bad),'bitpos',br.pos,'totalbits',(len(data)-8)*8,'trailing',(len(data)-8)*8-br.pos,'edges',tot,'disttop',stats.most_common(8))
 if bad:print('first',bad[0])
 return len(bad)
if __name__=='__main__':
 rows,wit=read_sma1();size,nb=write_sma2(rows,wit);print('wrote',size,'bytes');verify_sma2()
