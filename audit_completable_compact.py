import numpy as np
from collections import deque
NS=7256376
par=np.fromfile('/tmp/dvfec_si_type0_parent.bin',dtype='<u4').astype(np.int32)
cand=np.fromfile('/tmp/dvfec_si_type0_cand.bin',dtype='<u2')
dep=np.zeros(NS,dtype=np.uint8)
cost=np.zeros(NS,dtype=np.uint8);support=np.zeros(NS,dtype=np.uint8);maxblock=np.zeros(NS,dtype=np.uint8)
co={3:2,4:5,5:9}
rows=np.zeros((NS,11),dtype=np.uint16)
for i in range(1,NS):
 p=int(par[i]);k=int(dep[p]);dep[i]=k+1;rows[i,:k]=rows[p,:k];rows[i,k]=cand[i];rows[i,:k+1].sort()
for i in range(NS):
 k=int(dep[i]);u=0;c=0;mb=0
 for m0 in rows[i,:k]:
  m=int(m0);u|=m;pc=m.bit_count();c+=co[pc];mb=max(mb,pc)
 cost[i]=c;support[i]=u.bit_count();maxblock[i]=mb
print('depth6+support12',int(((dep>=6)&(support>=12)).sum()))
# edges
b=open('/tmp/dvfec_si_edges_pc.bin','rb').read();ne=len(b)//9
arr=np.frombuffer(b,dtype=np.uint8).reshape(ne,9)
ep=np.frombuffer(arr[:,0:4].copy().tobytes(),dtype='<u4').astype(np.int32)
ec=np.frombuffer(arr[:,4:8].copy().tobytes(),dtype='<u4').astype(np.int32)
et=arr[:,8]
# outdegree all scanpass edges
outdeg=np.bincount(ep,minlength=NS).astype(np.int32)
internal=cost<22
dense=(dep>=6)&(dep<=11)&(support>=12)&(maxblock<=5)
leafsuccess=dense&internal&(outdeg==0)
costterm=dense&(cost>=22)
print('internal',int(internal.sum()),'dense',int(dense.sum()),'dense internal',int((dense&internal).sum()),'costterm',int(costterm.sum()),'leafsuccess',int(leafsuccess.sum()))
# reverse adjacency, then seed costterm plus leafsuccess
rev=[[] for _ in range(NS)]
for s,t in zip(ep,ec):rev[int(t)].append(int(s))
good=(costterm|leafsuccess).copy()
q=deque(np.nonzero(good)[0].tolist())
while q:
 t=q.popleft()
 for s in rev[t]:
  if not good[s]:good[s]=1;q.append(s)
print('good all',int(good.sum()),'good internal',int((good&internal).sum()),'goodbranch internal nonzero',int((good&internal&(outdeg>0)).sum()))
# branching states defined scanpass outdegree >0 internal? counts
print('internal nonzero',int((internal&(outdeg>0)).sum()),'zero internal',int((internal&(outdeg==0)).sum()))
# good parents with at least one good child? compute alternative propagation strict witness
hasgoodchild=np.zeros(NS,dtype=bool)
for s,t in zip(ep,ec):
 if good[t]:hasgoodchild[s]=1
print('good internal with goodchild',int((good&internal&hasgoodchild).sum()),'good internal no goodchild',int((good&internal&~hasgoodchild).sum()))
