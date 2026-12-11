# independent replication: random injective labelings -> generalized safe-list colorability
import random
from collections import Counter

def test_row(tri,trials=200,seed=0):
 rng=random.Random(seed)
 cov=[set() for _ in range(13)]
 for T in tri:
  for a in T:
   for b in T:
    if a!=b:cov[a].add(b)
 hits=0;stats=[];examples=[]
 for t in range(trials):
  x=list(range(13));rng.shuffle(x)
  inv={a:v for v,a in enumerate(x)}
  lists=[]
  zero=False
  for T in tri:
   ls=[]
   for c in range(13):
    ok=True
    for v in T:
     pv=inv[(c-x[v])%13]
     if pv!=v and pv not in cov[v]:ok=False;break
    if ok:ls.append(c)
   lists.append(ls)
   if not ls:zero=True
  assign=[None]*len(tri)
  def bt():
   if all(z is not None for z in assign):return True
   best=None;opts=None
   for i in range(len(tri)):
    if assign[i] is not None:continue
    oo=[]
    for c in lists[i]:
     if all(assign[j] is None or not(set(tri[i])&set(tri[j])) or assign[j]!=c for j in range(len(tri))):oo.append(c)
    if opts is None or len(oo)<len(opts):best,opts=i,oo
   if not opts:return False
   for c in opts:
    assign[best]=c
    if bt():return True
   assign[best]=None;return False
  ok=(not zero) and bt()
  hits+=ok
  stats.append((tuple(sorted(len(z) for z in lists)),zero,ok))
  if ok and len(examples)<2:examples.append((x,lists,assign))
 return hits,Counter(z for z,zero,ok in stats),Counter(zero for z,zero,ok in stats),examples
rows=[]
for line in open('/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt'):
 p=line.split()
 if p[1]=='1fff':rows.append([int(x) for x in p[2:13]])
 if len(rows)>=10:break
for idx in range(5):
 tri=[[v for v in range(13) if m>>v&1] for m in rows[idx]]
 hits,sizes,zc,ex=test_row(tri,200,idx)
 print('row',idx,'hits',hits,'/200','zeroft',zc,'sizes_top',sizes.most_common(4))
 if ex:print(' example labels',ex[0][0],'listsizes',[len(z) for z in ex[0][1]],'assign',ex[0][2])
