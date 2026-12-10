import json,collections
exec(open('/tmp/r2h2handoff/verify_geo_witnesses.py').read().split('bad=[];total=0')[0])

def chrom_complement_factor(h,n,vs):
 # factor in G is complement of induced H component; chromatic number = clique cover number of H component
 m=len(vs);cla=[[] for _ in range(m)]
 for mask in range(1,1<<m):
  ids=[]
  for ii,x in enumerate(vs):
   if mask>>ii&1:ids.append(x)
  ok=True
  for ii,a in enumerate(ids):
   for b in ids[ii+1:]:
    if not(h[a]>>b&1):ok=False;break
   if not ok:break
  if ok:
   for ii in range(m):
    if mask>>ii&1:cla[ii].append(mask)
 def cov(mask,k):
  if mask.bit_count()<=k:return True
  if k<=0:return False
  v=(mask&-mask).bit_length()-1
  for c in cla[v]:
   if c&mask==c and cov(mask&~c,k-1):return True
  return cov(mask&~(1<<v),k-1)
 full=(1<<m)-1;r=0
 while not cov(full,r):r+=1
 crit=all(cov(full&~(1<<x),r-1) for x in range(m))
 return r,crit
for n in [8,9,10,11]:
 rows=[];seen=set()
 for l in open('/tmp/realization_witnesses.jsonl'):
  w=json.loads(l)
  if w['n']!=n or w['graph6'] in seen:continue
  seen.add(w['graph6']);h=decg6(w['graph6']);vis=0;comps=[]
  for v in range(n):
   if not vis>>v&1:
    st=[v];vis|=1<<v;c=[]
    while st:
     x=st.pop();c.append(x)
     for u in range(n):
      if h[x]>>u&1 and not vis>>u&1:vis|=1<<u;st.append(u)
    comps.append(c)
  sig=[]
  for c in comps:
   if len(c)>1:sig.append((len(c),)+chrom_complement_factor(h,n,c))
  rows.append((tuple(sorted(comps)),tuple(sorted(sig))))
 print('n',n,'factor sig distribution')
 C=collections.Counter(x[1] for x in rows)
 for k,v in C.most_common():print(' ',k,v)
