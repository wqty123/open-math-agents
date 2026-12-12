#!/usr/bin/env python3
import numpy as np
NS=7256376
par=np.fromfile('/tmp/dvfec_si_type0_parent.bin',dtype='<u4').astype(np.int32)
cand=np.fromfile('/tmp/dvfec_si_type0_cand.bin',dtype='<u2')
# depths
dep=np.zeros(NS,dtype=np.uint8)
for i in range(1,NS): dep[i]=dep[par[i]]+1
print('depth counts',{d:int((dep==d).sum()) for d in range(12)})
# target: depth>=6 and support>=12; cost/linearity already scan-valid
# reconstruct enough rows recursively level by level. Store 11 u16 per state compressed if needed
rows=np.zeros((NS,11),dtype=np.uint16)
for i in range(1,NS):
 p=int(par[i]);k=int(dep[p]);rows[i,:k]=rows[p,:k];rows[i,k]=cand[i];rows[i,:k+1].sort()
support=np.zeros(NS,dtype=np.uint8)
for i in range(NS):
 u=0
 k=int(dep[i])
 for m in rows[i,:k]:u|=int(m)
 support[i]=int(u.bit_count() if hasattr(int(u),'bit_count') else bin(u).count('1'))
istarget=(dep>=6)&(support>=12)
print('target count',int(istarget.sum()),'bydepth',{d:int(((dep==d)&istarget).sum()) for d in range(6,12)})
# read pc edges 9-byte records packed continuously
b=open('/tmp/dvfec_si_edges_pc.bin','rb').read();ne=len(b)//9
arr=np.frombuffer(b,dtype=np.uint8).reshape(ne,9)
ep=np.frombuffer(arr[:,0:4].copy().tobytes(),dtype='<u4').reshape(ne)
ec=np.frombuffer(arr[:,4:8].copy().tobytes(),dtype='<u4').reshape(ne)
et=arr[:,8]
print('edges',ne,'types',np.bincount(et,minlength=3))
ince=np.bincount(ec,minlength=NS).astype(np.int64)
inref=np.bincount(ec[et!=0],minlength=NS).astype(np.int64)
wt=istarget.astype(np.int64);we=ince.copy();wr=inref.copy()
for i in range(NS-1,0,-1):
 p=par[i];wt[p]+=wt[i];we[p]+=we[i];wr[p]+=wr[i]
d9=np.nonzero(dep==9)[0]
print('d9 target sum/max',int(wt[d9].sum()),int(wt[d9].max()),'childEdge sum/max',int(we[d9].sum()),int(we[d9].max()),'childRef sum/max',int(wr[d9].sum()),int(wr[d9].max()))
print('shallow target depth<9',int(istarget[dep<9].sum()),'shallow edge child<=8',int(ince[dep<=8].sum()))
def greedy(vals,W):
 cur=0;out=[]
 for x0 in vals:
  x=int(x0)
  if cur+x>W:out.append(cur);cur=0
  cur+=x
 out.append(cur);return out
for W in [4096,8192]:
 for nm,a in [('target',wt),('childEdges',we),('childRefs',wr),('target+childRefs',wt+wr)]:
  ch=greedy(a[d9],W);s=sum(ch)
  print('W',W,nm,'bins',len(ch),'util',s/(len(ch)*W),'mean',s/len(ch),'p50',float(np.quantile(ch,.5)),'max',max(ch),'over',sum(x>W for x in ch))
 comb=[];ct=ce=0
 for t,e in zip(wt[d9],we[d9]):
  t=int(t);e=int(e)
  if ct+t>W or ce+e>W:comb.append((ct,ce));ct=ce=0
  ct+=t;ce+=e
 comb.append((ct,ce));ts=sum(x[0] for x in comb);es=sum(x[1] for x in comb)
 print('W',W,'combined','bins',len(comb),'targetutil',ts/(len(comb)*W),'edgeutil',es/(len(comb)*W),'meanT',ts/len(comb),'meanE',es/len(comb),'maxT',max(x[0] for x in comb),'maxE',max(x[1] for x in comb))
