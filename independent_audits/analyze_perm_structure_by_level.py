import csv,struct,collections
D=open('/tmp/sicm0001_edges.bin','rb').read();I=sum(i<<(4*i) for i in range(13))
rows=list(csv.DictReader(open('/tmp/sicm0001_scanchunk_index.csv')))
for lev in ['8','9','10']:
 agg=collections.Counter();types=collections.Counter()
 for r in rows:
  if r['lev']!=lev:continue
  es=int(r['edge_start']);ne=int(r['edges'])
  for k in range(ne):
   off=24*(es+k);raw=D[off+10];p=struct.unpack_from('<Q',D,off+16)[0]
   if raw==0:types[0]+=1
   elif p==I:types[1]+=1
   else:types[2]+=1;agg[p]+=1
 def cls(p):
  ds=[(p>>(4*i))&15 for i in range(13)];moved=[i for i in range(13) if ds[i]!=i]
  inv=all(ds[ds[i]]==i for i in range(13))
  adj=inv and all(abs(ds[i]-i)==1 for i in moved)
  return len(moved),inv,adj
 cat=collections.Counter();N=sum(agg.values())
 for p,c in agg.items():
  m,i,a=cls(p)
  if i:cat['invol']+=c
  if a:cat['adjinvol']+=c
  if m==2 and i:cat['trans']+=c
  if m==2 and a:cat['adjtrans']+=c
 print('lev',lev,'types',types,'type2',N,'distinct',len(agg),{k:(v,v/N if N else 0) for k,v in cat.items()})
