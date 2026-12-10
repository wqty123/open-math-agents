def parse(line):
 a,b=line.strip().split('|');aa=a.split();return list(map(int,aa[2:])),list(map(int,b.split()))
def edges_for(ms):
 covered=set()
 for m in ms:
  vs=[i for i in range(13) if m>>i&1]
  for ii,x in enumerate(vs):
   for y in vs[ii+1:]:covered.add((x,y))
 return [(i,j) for j in range(13) for i in range(j) if (i,j) not in covered]
def factor_edges(r):
 out=[]
 for z in range(1,7):
  a=(r+z)%13;b=(r+13-z)%13
  if a>b:a,b=b,a
  out.append((a,b))
 return out
rows=[parse(x) for x in open('/home/ubuntu/attachments/4bf141e0-d38a-4cab-94a4-040070c3fc31/r2exact5_rows.txt')]
rec=[list(map(int,line.split()[1:])) for line in open('/tmp/r2exact5_recolored_large_fixedfactor.txt')]
bad=[];stats=[]
for ix,(ms,oldlc) in enumerate(rows):
 lc=rec[ix]
 proper=len(lc)==len(ms) and all(0<=c<5 for c in lc)
 for a in range(len(ms)):
  for b in range(a+1,len(ms)):
   if ms[a]&ms[b] and lc[a]==lc[b]:proper=False
 if not proper:bad.append((ix,'large'));continue
 edges=edges_for(ms);eset=set(edges);vf=[0]*13
 for m,c in zip(ms,lc):
  for v in range(13):
   if m>>v&1:vf[v]|=1<<c
 sel=set()
 for c in range(5):
  for e in factor_edges(c):
   if e in eset and not ((vf[e[0]]|vf[e[1]])>>c&1):sel.add(e)
 used=[0]*13;ok=True
 for c in range(5):
  for e in factor_edges(c):
   if e in sel:
    i,j=e
    if (used[i]|used[j])>>c&1:ok=False
    used[i]|=1<<c;used[j]|=1<<c
 if not ok:bad.append((ix,'matching'));continue
 rd=[0]*13;res=[]
 for e in edges:
  if e not in sel:rd[e[0]]+=1;rd[e[1]]+=1;res.append(e)
 if max(rd)>8:bad.append((ix,'deg',max(rd)));continue
 X={v for v in range(13) if rd[v]==8}
 par=list(range(13))
 def find(x):
  while par[x]!=x:par[x]=par[par[x]];x=par[x]
  return x
 cyc=False
 for i,j in res:
  if i in X and j in X:
   a,b=find(i),find(j)
   if a==b:cyc=True;break
   par[a]=b
 if cyc:bad.append((ix,'cycle'));continue
 stats.append((len(sel),len(X)))
print('rows',len(stats),'bad',len(bad),bad[:5])
print('low min max avg',min(z[0] for z in stats),max(z[0] for z in stats),sum(z[0] for z in stats)/len(stats))
print('crit hist',__import__('collections').Counter(z[1] for z in stats))
