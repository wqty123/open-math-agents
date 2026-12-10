exec(open('/tmp/test_restrict.py').read().split('rows=')[0])
def factor_edges(r):
 out=[]
 for z in range(1,7):
  a=(r+z)%13;b=(r+13-z)%13
  if a>b:a,b=b,a
  out.append((a,b))
 return out
rows=[parse(x) for x in open('/home/ubuntu/attachments/4bf141e0-d38a-4cab-94a4-040070c3fc31/r2exact5_rows.txt')]
bad=[];stats=[];fixed=0
for ix,line in enumerate(open('/tmp/r2exact5_factor_subsets128.txt')):
 ri,x=map(int,line.split());assert ri==ix
 fs=[(x>>(4*z))&15 for z in range(5)]
 ms,lc=rows[ix];edges=edges_for(ms);eset=set(edges)
 if len(set(fs))!=5 or any(f>12 for f in fs):bad.append((ix,'factors'));continue
 vf=[0]*13
 for m,c in zip(ms,lc):
  for v in range(13):
   if m>>v&1:vf[v]|=1<<c
 used=[0]*13;low=[[] for _ in range(5)]
 for c,f in enumerate(fs):
  for e in factor_edges(f):
   if e not in eset:continue
   i,j=e
   if (vf[i]|vf[j])>>c&1:continue
   low[c].append(e)
   if (used[i]|used[j])>>c&1:bad.append((ix,'matching'));break
   used[i]|=1<<c;used[j]|=1<<c
 if bad and bad[-1][0]==ix:continue
 rd=[0]*13;res=[]
 lowhit=[0]*13
 for c in range(5):
  for i,j in low[c]:lowhit[i]+=1;lowhit[j]+=1
 for i,j in edges:
  if any(e==(i,j) for ee in low for e in ee):continue
  rd[i]+=1;rd[j]+=1;res.append((i,j))
 # inefficient membership but fine maybe; redo properly below
 if ix==0:pass
 # recompute using selected set
 sel=set(e for ee in low for e in ee);rd=[0]*13;res=[]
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
 stats.append((sum(len(z) for z in low),len(X),x))
print('rows',len(stats),'bad',len(bad),bad[:5])
print('low min max avg',min(z[0] for z in stats),max(z[0] for z in stats),sum(z[0] for z in stats)/len(stats))
print('crit hist',__import__('collections').Counter(z[1] for z in stats))
print('fixed',sum(1 for z in stats if z[2]==0x43210))
