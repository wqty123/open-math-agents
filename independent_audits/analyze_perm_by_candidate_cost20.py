import csv,struct,collections,statistics,math
rows=[r for r in csv.DictReader(open('/tmp/sicm0001_scanchunk_index.csv')) if r['lev']=='10']
D=open('/tmp/sicm0001_edges.bin','rb').read();I=sum(i<<(4*i) for i in range(13))
agg=collections.defaultdict(collections.Counter)
for r in rows:
 mask=int(r['mask']);es=int(r['edge_start']);ne=int(r['edges'])
 for k in range(ne):
  off=24*(es+k)
  if D[off+10]:
   p=struct.unpack_from('<Q',D,off+16)[0]
   if p!=I:agg[mask][p]+=1
stats=[]
for mask,cnt in agg.items():
 n=sum(cnt.values());ent=-sum((c/n)*math.log2(c/n) for c in cnt.values())
 stats.append((mask,n,len(cnt),ent,cnt.most_common(1)[0][1]/n,cnt.most_common(5)))
print('candidates with type2',len(stats),'total',sum(x[1] for x in stats))
print('distinct/candidate mean median max',statistics.mean(x[2] for x in stats),statistics.median(x[2] for x in stats),max(x[2] for x in stats))
print('entropy mean/median/max',statistics.mean(x[3] for x in stats),statistics.median(x[3] for x in stats),max(x[3] for x in stats))
print('topshare mean/min/max',statistics.mean(x[4] for x in stats),min(x[4] for x in stats),max(x[4] for x in stats))
print('low entropy/top examples')
for x in sorted(stats,key=lambda x:x[3])[:15]:print(x[0],'n',x[1],'d',x[2],'H',round(x[3],2),'top',round(x[4],3),[hex(p) for p,c in x[5][:3]])
print('high entropy examples')
for x in sorted(stats,key=lambda x:x[3])[-10:]:print(x[0],'n',x[1],'d',x[2],'H',round(x[3],2),'top',round(x[4],3))
# weighted conditional entropy
N=sum(x[1] for x in stats);H=sum((x[1]/N)*x[3] for x in stats)
print('weighted conditional entropy bits',H,'vs global entropy about11.37')
