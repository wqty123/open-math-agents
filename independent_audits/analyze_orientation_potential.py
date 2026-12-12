# Upper-bound potential of reorienting child representatives to maximize identity witnesses.
# Binary cost model: definition edge currently identity/free; reorientation can make one reference permutation class identity
# but makes definition and all other classes nonidentity.
import struct,collections
D=open('/tmp/sicm0001_edges.bin','rb').read();I=sum(i<<(4*i) for i in range(13))
bychild=collections.defaultdict(collections.Counter)
refs=0
for k in range(len(D)//24):
 off=24*k;cid=struct.unpack_from('<I',D,off+4)[0]
 if D[off+10]:
  p=struct.unpack_from('<Q',D,off+16)[0]
  bychild[cid][p]+=1;refs+=1
curid=sum(cnt.get(I,0) for cnt in bychild.values())
potential_gain=0;improved=0;bestclasses=collections.Counter();ties=0
for cid,cnt in bychild.items():
 n1=cnt.get(I,0)
 bestp,bestc=max(cnt.items(),key=lambda z:z[1])
 # choose nonidentity class only if net positive versus staying as-is
 gain=bestc-n1-1 if bestp!=I else 0
 if gain>0:
  improved+=1;potential_gain+=gain;bestclasses[bestp]+=1
print('referenced children',len(bychild),'refs',refs,'current identity refs',curid,curid/refs)
print('improvable children',improved,'potential net extra identity refs',potential_gain,'upper identity frac',(curid+potential_gain)/refs)
print('mean gain/improved',potential_gain/max(1,improved),'bestclass distinct',len(bestclasses),'top',[(hex(p),c) for p,c in bestclasses.most_common(10)])
# distribution of best gain
gains=[]
for cid,cnt in bychild.items():
 n1=cnt.get(I,0);bestp,bestc=max(cnt.items(),key=lambda z:z[1])
 gain=bestc-n1-1 if bestp!=I else 0
 if gain>0:gains.append(gain)
print('gain hist',collections.Counter(gains).most_common(15),'max',max(gains or [0]))
