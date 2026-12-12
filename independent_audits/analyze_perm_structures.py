import struct,collections
D=open('/tmp/sicm0001_edges.bin','rb').read();n=len(D)//24;identity52=sum(i<<(4*i) for i in range(13))
pf=collections.Counter()
for k in range(n):
 off=24*k
 if D[off+10]!=0:
  perm=struct.unpack_from('<Q',D,off+16)[0]
  if perm!=identity52:pf[perm]+=1

def ds52(p):return [(p>>(4*i))&15 for i in range(13)]
def cls(p):
 ds=ds52(p);moved=sum(ds[i]!=i for i in range(13))
 invol=all(ds[ds[i]]==i for i in range(13))
 if invol:
  return f'invol_moved{moved}'
 # shortest insertion-ish rotation: one cycle plus fixed points
 seen=set();cycs=[]
 for i in range(13):
  if i in seen:continue
  c=[];x=i
  while x not in seen:
   seen.add(x);c.append(x);x=ds[x]
  cycs.append(c)
 nontriv=sorted((len(c) for c in cycs if len(c)>1))
 return 'cycles_'+'_'.join(map(str,nontriv))
classes=collections.Counter();dclasses=collections.Counter()
examples={}
for p,c in pf.items():
 cl=cls(p);classes[cl]+=c;dclasses[cl]+=1;examples.setdefault(cl,p)
N=sum(pf.values())
print('total',N,'distinct',len(pf))
print('weighted top classes')
for cl,c in classes.most_common(20):print(cl,c,c/N,'distinct',dclasses[cl],'example',hex(examples[cl]))
for name,pred in [
 ('single_transposition',lambda cl:cl=='invol_moved2'),
 ('any_involution',lambda cl:cl.startswith('invol_')),
]:
 c=sum(v for k,v in classes.items() if pred(k));d=sum(v for k,v in dclasses.items() if pred(k))
 print(name,'edges',c,c/N,'distinct',d)
# cumulative coverage including identity if fast path invol+identity
print('noninvol edges',sum(v for k,v in classes.items() if not k.startswith('invol_')),'distinct',sum(v for k,v in dclasses.items() if not k.startswith('invol_')))
