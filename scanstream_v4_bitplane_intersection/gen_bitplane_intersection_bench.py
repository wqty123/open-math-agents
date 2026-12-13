import struct
# reconstruct type0 rows for first 4097 scan states
path='/tmp/e19scanprod/sicm0001_edges_v1.bin'
data=open(path,'rb').read();ne=(len(data)-96)//24
NS=5000
par=[0]*NS;cand=[0]*NS
for z in range(ne):
 q=96+z*24;p,c=struct.unpack_from('<II',data,q);a=struct.unpack_from('<H',data,q+8)[0];typ=data[q+10]
 if typ==0 and c<NS:par[c]=p;cand[c]=a
rows=[[] for _ in range(NS)]
for i in range(1,NS):
 rows[i]=sorted(rows[par[i]]+[cand[i]])
# lanes states 1..4096
W=4096;states=list(range(1,W+1))
# bitplane integer helper: bit lane index l set if line j has vertex v / cand vertex
def mkplane(pred):
 x=0
 for l,s in enumerate(states):
  if pred(s,l):x|=1<<l
 return x
planes=[]
for j in range(11):
 for v in range(13):
  planes.append((f'r{j}v{v}',mkplane(lambda s,l,j=j,v=v: j<len(rows[par[s]]) and ((rows[par[s]][j]>>v)&1))))
for v in range(13):planes.append((f'c{v}',mkplane(lambda s,l,v=v:(cand[s]>>v)&1)))
# expr overlap of 13 lane masks
def overlap(xs):
 terms=[]
 for i in range(13):
  for j in range(i+1,13):terms.append(f'({xs[i]} &&& {xs[j]})')
 return ' ||| '.join(terms) if terms else '0'
parts=[]
for j in range(11):
 xs=[f'({planes[j*13+v][0]} &&& c{v})' for v in range(13)]
 parts.append(overlap(xs))
viol=' ||| '.join('('+p+')' for p in parts)
# choose a single valid edge as positive control; negative control flips a bit in first row plane in generated variant later
out=['import E19m.TerminalCompute\n\nnamespace BitplaneIntersectionBench\nset_option maxRecDepth 1000000\n']
for name,x in planes:
 out.append(f'def {name} : Nat := 0x{x:x}\n')
out.append('\ndef violations : Nat :=\n  '+viol+'\n')
out.append('''
set_option maxHeartbeats 2000000 in
theorem no_violations : violations = 0 := by
  decide +kernel

end BitplaneIntersectionBench
''')
open('/tmp/BitplaneIntersection4096Bench.lean','w').write(''.join(out))
print('written',sum(len(x) for x in out),'planes',len(planes),'rows0lens',len(rows[1]),len(rows[4096]))
