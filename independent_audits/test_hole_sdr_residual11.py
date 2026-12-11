# Hole-SDR test for all residual11 depth11 triple rows.
import struct,pickle,time,collections
# simple augmenting bipartite matching, blocks->vertices in block
def hole_sdr(blocks):
 bs=[[v for v in range(13) if m>>v&1] for m in blocks]
 order=sorted(range(len(bs)),key=lambda i:len(bs[i]))
 matchv={};assign={}
 def aug(i,seen):
  for v in bs[i]:
   if v in seen:continue
   seen.add(v)
   if v not in matchv or aug(matchv[v],seen):
    matchv[v]=i;assign[i]=v;return True
  return False
 for i in order:
  if not aug(i,set()):return None
 return [assign[i] for i in range(len(bs))]
rows=[]
for line in open('/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt'):
 p=line.split()
 if p[1]=='1fff':rows.append([int(x) for x in p[2:13]])
ext=open('/tmp/leafcensus/d11s13_leafpeel_extstream.bin','rb').read()
idxs=[]
for z in range(len(rows)):
 typ,resm,init,active,seq=struct.unpack_from('<IBBHQ',ext[z*32:(z+1)*32])
 if resm==11:idxs.append(z)
print('rows',len(idxs),flush=True)
bad=[];hallmind=[];hist=collections.Counter();t=time.time()
for z in idxs:
 a=hole_sdr(rows[z])
 if a is None:bad.append(z)
 else:hist[len(set(a))]+=1
print('success',len(idxs)-len(bad),'bad',len(bad),bad[:20],'time',time.time()-t)
# finite Hall deficiencies: min |N(T)|-|T| for small subsets brute force for first few hundred? use max matching deficiency instead
def deficiency(blocks):
 bs=[[v for v in range(13) if m>>v&1] for m in blocks]
 # max matching size; Hall deficiency max |T|-|N(T)| = q - maxmatch generalized for neighborhood constraints
 return len(bs)-(len(hole_sdr(blocks) or []) if hole_sdr(blocks) else -1)
pickle.dump(bad,open('/tmp/hole_sdr_res11_bad.pkl','wb'))
