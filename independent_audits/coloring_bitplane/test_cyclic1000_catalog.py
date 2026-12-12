import re,time,struct
import numpy as np
# parse rows
s=open('/home/ubuntu/attachments/eb785835-816d-4c2d-9b2e-8379cc28300f/CanonicalScale1000ChunkMatrix.lean').read()
rows=[([int(x) for x in m.group(1).split(',')],int(m.group(2))) for m in re.finditer(r'\(\[([0-9,]+)\],(\d+)\)',s)]
# parse cyclic perm catalog
D=open('/tmp/d13mp002_sicm_cyclic.bin','rb').read();npn=struct.unpack_from('<I',D,12)[0]
P=np.array([[(struct.unpack_from('<Q',D,16+8*i)[0]>>(5*x))&31 for x in range(13)] for i in range(npn)],dtype=np.uint8)
pairs=[(i,j) for i in range(13) for j in range(i+1,13)]
st=time.time();counts=[];first=[];bad=[]
for ri,(large,packed) in enumerate(rows):
 covered=[]
 for i,j in pairs:
  pm=(1<<i)|(1<<j)
  covered.append(any(pm & ~x ==0 for x in large))
 active=[(i,j,k) for k,(i,j) in enumerate(pairs) if not covered[k]]
 cons=[]
 for ordidx,(i,j,k) in enumerate(active):
  idx=len(large)+ordidx;c=(packed>>(4*idx))&15
  cons.append((i,j,c))
 ok=np.ones(len(P),dtype=bool)
 for i,j,c in cons:
  ok &= ((P[:,i].astype(np.uint8)+P[:,j].astype(np.uint8))%13)==c
 ids=np.nonzero(ok)[0]
 counts.append(len(ids))
 if len(ids):first.append(int(ids[0]))
 else:bad.append(ri)
print('catalog permutation witness rows',len(rows)-len(bad),'/',len(rows),'bad',bad[:20])
print('solutions per row min/avg/max',min(counts),sum(counts)/len(counts),max(counts),'unique first',len(set(first)))
print('time',time.time()-st)
print('first20',list(zip(range(20),first[:20],counts[:20])))
