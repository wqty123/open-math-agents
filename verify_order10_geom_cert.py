#!/usr/bin/env python3
# Independent verifier for O10G order10 geometric certificate.
import struct,sys,hashlib,lzma
from itertools import combinations
from collections import Counter

def unpack_adj(x,n=10):
 a=[0]*n;bit=0
 for j in range(1,n):
  for i in range(j):
   if x>>bit&1:a[i]|=1<<j;a[j]|=1<<i
   bit+=1
 return a
def unpack_order(x):
 order=[(x>>(4*i))&15 for i in range(10)]
 if sorted(order)!=list(range(10)):raise ValueError('bad order permutation')
 return order
def unpack_color(x):return [(x>>(2*i))&3 for i in range(10)]
def comp(h):
 g=[0]*10
 for i,j in combinations(range(10),2):
  if not h[i]>>j&1:g[i]|=1<<j;g[j]|=1<<i
 return g
def enum_colors(h,order):
 col=[-1]*10
 def rec(z,usedcnt):
  if z==10:yield tuple(col);return
  v=order[z];forbid=0
  for u in range(10):
   if col[u]>=0 and h[v]>>u&1:forbid|=1<<col[u]
  for c in range(min(usedcnt+1,3)):
   if not forbid>>c&1:
    col[v]=c;yield from rec(z+1,max(usedcnt,c+1));col[v]=-1
 yield from rec(0,0)
def direct_data(h,color):
 g=comp(h)
 D=sorted((i,j) for i,j in combinations(range(10),2) if (g[i]>>j&1) and color[i]!=color[j])
 groups=set()
 for e in D:groups.add(e)
 for t in combinations(range(10),3):
  if len({color[x] for x in t})==3 and all(tuple(sorted(e)) in D for e in combinations(t,2)):groups.add(t)
 groups=sorted(groups)
 edgegroups={e:[] for e in D}
 for gi,gp in enumerate(groups):
  for e0 in combinations(sorted(gp),2):
   e=tuple(sorted(e0))
   if e in edgegroups:edgegroups[e].append(gi)
 return D,groups,edgegroups
def legal_mask(D,groups,edgegroups,covered,mem):
 beste=None;bestopts=None
 for e in D:
  if e in covered:continue
  av=[]
  for gi in edgegroups[e]:
   gp=groups[gi]
   if any(mem[x]>=2 for x in gp):continue
   if any(tuple(sorted(z)) in covered for z in combinations(gp,2)):continue
   av.append(gi)
  if not av:return None,0,True
  if bestopts is None or len(av)<len(bestopts):beste=e;bestopts=av
 mask=0
 for gi in sorted(bestopts):mask|=1<<gi
 return beste,mask,False

def validate_positive(h,order,color,masks):
 g=comp(h)
 # canonical restricted-growth relative to certificate order
 seen={}
 for v in order:
  if color[v] not in seen:
   if color[v]!=len(seen):return False,'noncanonical color'
   seen[color[v]]=1
 for i,j in combinations(range(10),2):
  if h[i]>>j&1 and color[i]==color[j]:return False,'improper color'
 D=set(tuple(sorted(e)) for e in combinations(range(10),2) if (g[e[0]]>>e[1]&1) and color[e[0]]!=color[e[1]])
 covered=[];mem=[0]*10
 for m in masks:
  vs=[x for x in range(10) if m>>x&1]
  if len(vs) not in (2,3):return False,'bad clique size'
  if len({color[x] for x in vs})!=len(vs):return False,'nontransverse'
  for a,b in combinations(vs,2):
   if not g[a]>>b&1:return False,'not clique'
   covered.append(tuple(sorted((a,b))))
  for x in vs:mem[x]+=1
 if max(mem)>2:return False,'incidence'
 if len(covered)!=len(set(covered)) or set(covered)!=D:return False,'cover mismatch'
 excess=sum(m.bit_count()-1 for m in masks);support=23-excess
 if excess not in (10,11) or support not in (12,13):return False,'terminal arithmetic'
 return True,(excess,support)

def verify(path='/home/ubuntu/order10_geom_cert.bin'):
 buf=open(path,'rb').read();pos=0
 if buf[:4]!=b'O10G':raise ValueError('magic')
 pos=4;ver,rows=struct.unpack_from('<BH',buf,pos);pos+=3
 if ver!=1:raise ValueError('version')
 st=Counter();positives=[]
 def parse_tree(D,groups,edgegroups,pos):
  mem=[0]*10;covered=set()
  def rec(pos,excess):
   st['nodes']+=1
   if excess>11:
    if buf[pos]!=0+1:raise ValueError('expected excess leaf')
    st['excess']+=1;return pos+1
   if len(covered)==len(D):
    if excess in (10,11):raise ValueError('unexpected terminal success')
    if buf[pos]!=2:raise ValueError('expected lowexcess leaf')
    st['lowexcess']+=1;return pos+1
   e,mask,dead=legal_mask(D,groups,edgegroups,covered,mem)
   if dead:
    if buf[pos]!=0:raise ValueError('expected dead leaf')
    st['dead']+=1;return pos+1
   if buf[pos]!=3:raise ValueError('expected branch')
   got=struct.unpack_from('<I',buf,pos+1)[0]
   if got!=mask:raise ValueError(('branch mask mismatch',got,mask))
   st['branch']+=1;pos+=5
   for gi in range(32):
    if not mask>>gi&1:continue
    if gi>=len(groups):raise ValueError('branch outside groups')
    gp=groups[gi]
    for x in gp:mem[x]+=1
    new=[]
    for z0 in combinations(sorted(gp),2):
     z=tuple(sorted(z0))
     if z not in covered:covered.add(z);new.append(z)
    pos=rec(pos,excess+len(gp)-1)
    for z in new:covered.remove(z)
    for x in gp:mem[x]-=1
   return pos
  return rec(pos,0)
 for ri in range(rows):
  adj,ordpack=struct.unpack_from('<QQ',buf,pos);pos+=16
  h=unpack_adj(adj);order=unpack_order(ordpack);posflag=buf[pos];pos+=1
  if posflag==1:
   cpack=struct.unpack_from('<I',buf,pos)[0];pos+=4;color=unpack_color(cpack)
   q=buf[pos];pos+=1;masks=list(struct.unpack_from('<'+'H'*q,buf,pos));pos+=2*q
   ok,info=validate_positive(h,order,color,masks)
   if not ok:raise ValueError(('positive witness invalid',ri,info))
   positives.append(ri);st['positive']+=1
  elif posflag==0:
   for color in enum_colors(h,order):
    st['colorings']+=1
    D,groups,edgegroups=direct_data(h,color)
    if len(groups)>=32:raise ValueError('too many groups')
    pos=parse_tree(D,groups,edgegroups,pos)
  else:raise ValueError('bad row flag')
 if pos!=len(buf):raise ValueError(('trailing bytes',len(buf)-pos))
 print('VERIFY OK rows',rows,'positives',positives,'stats',st,'rawsha',hashlib.sha256(buf).hexdigest())
if __name__=='__main__':verify(*(sys.argv[1:] or []))
