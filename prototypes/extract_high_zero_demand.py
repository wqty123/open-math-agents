import collections
out=[]
for idx,l in enumerate(open('/tmp/e19full/exact5_data/biglines_K5_d11.txt')):
 ms=list(map(int,l.split()[2:]));rep=[0]*13
 for x in ms:
  for v in range(13):
   if x>>v&1:rep[v]+=1
 rc=collections.Counter(rep);D=5*rc.get(0,0)+3*rc.get(1,0)+rc.get(2,0)
 if D>=15:out.append((idx,D,l.strip()))
print('n',len(out),collections.Counter(x[1] for x in out))
open('/tmp/d11_highzero.txt','w').write('\n'.join(x[2] for x in out)+'\n')
open('/tmp/d11_highzero_meta.txt','w').write('\n'.join(f'{x[0]} {x[1]}' for x in out)+'\n')
