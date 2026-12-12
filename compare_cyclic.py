import numpy as np
# parse kernel compact artifact entries
p='/home/ubuntu/attachments/44e85e53-772d-4f0f-9445-26b2f63586ee/d13mp002_dvfec.bin'
b=open(p,'rb').read();pos=16+8*1264; vals=[]
while pos<len(b):
 x=b[pos];pos+=1
 if x==255:x=b[pos]|(b[pos+1]<<8);pos+=2
 vals.append(x)
print('parsed',len(vals),'end',pos,len(b),'escapes',sum(x>=255 for x in vals))
# derive target order indices from allstate output
NS=7256376
par=np.fromfile('/tmp/dvfec_si_type0_parent.bin',dtype='<u4').astype(np.int64)
cand=np.fromfile('/tmp/dvfec_si_type0_cand.bin',dtype='<u2')
perm=np.fromfile('/tmp/dvfec_compact_cyclic_permidx.bin',dtype='<u2')
dep=np.zeros(NS,dtype=np.uint8)
for i in range(1,NS):dep[i]=dep[par[i]]+1
rows=np.zeros((NS,11),dtype=np.uint16)
for i in range(1,NS):
 pp=int(par[i]);k=int(dep[pp]);rows[i,:k]=rows[pp,:k];rows[i,k]=cand[i];rows[i,:k+1].sort()
mine=[]
for i in range(NS):
 if dep[i]>=6:
  u=0
  for m in rows[i,:dep[i]]:u|=int(m)
  if bin(u).count('1')>=12:mine.append(int(perm[i]))
print('mine',len(mine))
if len(mine)==len(vals):
 dif=[i for i,(a,z) in enumerate(zip(mine,vals)) if a!=z]
 print('diffs',len(dif),'first',[(i,mine[i],vals[i]) for i in dif[:5]])
 print('max mine',max(mine),'max artifact',max(vals),'mean mine',sum(mine)/len(mine),'mean artifact',sum(vals)/len(vals))
