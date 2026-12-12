import csv,struct,collections,statistics
# aggregate type2 perm distinct/count per cost20 parent chunk using scan-order index ranges
rows=[r for r in csv.DictReader(open('/tmp/sicm0001_scanchunk_index.csv')) if r['lev']=='10']
D=open('/tmp/sicm0001_edges.bin','rb').read();I=sum(i<<(4*i) for i in range(13))
agg=collections.defaultdict(collections.Counter)
for r in rows:
 pc=int(r['chunk_in_batch']);es=int(r['edge_start']);ne=int(r['edges'])
 for k in range(ne):
  off=24*(es+k)
  if D[off+10]:
   p=struct.unpack_from('<Q',D,off+16)[0]
   if p!=I:agg[pc][p]+=1
stats=[]
for pc,cnt in agg.items():
 stats.append((pc,sum(cnt.values()),len(cnt),max(cnt.values()),cnt.most_common(1)[0][1]/sum(cnt.values())))
print('chunks',len(stats),'type2 total',sum(x[1] for x in stats))
print('distinct mean/median/max',statistics.mean(x[2] for x in stats),statistics.median(x[2] for x in stats),max(x[2] for x in stats))
print('edges/type2chunk mean',statistics.mean(x[1] for x in stats),'ratio mean',statistics.mean(x[1]/x[2] for x in stats if x[2]))
print('topperm share mean/max',statistics.mean(x[4] for x in stats),max(x[4] for x in stats))
print('worst ratios',sorted((x[1]/x[2],x[0],x[1],x[2],x[4]) for x in stats if x[2])[:10])
print('best ratios',sorted((x[1]/x[2],x[0],x[1],x[2],x[4]) for x in stats if x[2])[-10:])
# top fixed coverage per chunk
cover=[]
for pc,cnt in agg.items():
 n=sum(cnt.values())
 cover.append((sum(c for _,c in cnt.most_common(10))/n,sum(c for _,c in cnt.most_common(50))/n,pc,n,len(cnt)))
print('top10 cover mean/min/max',statistics.mean(x[0] for x in cover),min(x[0] for x in cover),max(x[0] for x in cover))
print('top50 cover mean/min/max',statistics.mean(x[1] for x in cover),min(x[1] for x in cover),max(x[1] for x in cover))
