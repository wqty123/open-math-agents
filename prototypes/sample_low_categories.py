import collections,random
random.seed(1)
cats=collections.defaultdict(list)
for idx,l in enumerate(open('/tmp/e19full/exact5_data/biglines_K5_d11.txt')):
 ms=list(map(int,l.split()[2:]));rep=[0]*13
 for x in ms:
  for v in range(13):
   if x>>v&1:rep[v]+=1
 rc=collections.Counter(rep);q=rc.get(1,0);s=rc.get(2,0);sup=len([x for x in rep if x]);low=q+s
 key=(sup,low,q,s)
 if len(cats[key])<30:cats[key].append((idx,l.strip()))
print('categories',len(cats))
with open('/tmp/lowcat_samples.txt','w') as f,open('/tmp/lowcat_meta.txt','w') as g:
 for key,arr in sorted(cats.items()):
  for idx,l in arr:f.write(l+'\n');g.write(f'{idx} '+' '.join(map(str,key))+'\n')
print('sample rows',sum(len(x) for x in cats.values()))
for key in sorted(cats):print(key,len(cats[key]))
