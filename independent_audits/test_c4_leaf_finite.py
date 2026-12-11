import itertools,sys
adj={i:set() for i in range(8)}
def link(x,y):adj[x].add(y);adj[y].add(x)
for x,y in [(0,1),(1,2),(2,3),(3,0)]:link(x,y)
inc=[(3,0),(0,1),(1,2),(2,3)]
for i,(a,b) in enumerate(inc):link(4+i,a);link(4+i,b)
def colorable(L):
 asg={}
 def bt():
  if len(asg)==len(L):return True
  best=None;opts=None
  for v in range(len(L)):
   if v in asg:continue
   av=[c for c in L[v] if all(asg.get(u)!=c for u in adj[v])]
   if opts is None or len(av)<len(opts):best=v;opts=av
   if not av:return False
  for c in opts:
   asg[best]=c
   if bt():return True
   del asg[best]
  return False
 return bt()
tot=ok=0
for f in itertools.product(range(5),repeat=4):
 core=[]
 for i,j in [(0,1),(1,2),(2,3),(3,0)]:core.append([c for c in range(5) if c not in {f[i],f[j]}])
 choices=[list(itertools.combinations([c for c in range(5) if c!=f[i]],2)) for i in range(4)]
 for ls in itertools.product(*choices):
  tot+=1
  if colorable(core+[list(x) for x in ls]):ok+=1
  else:
   print('BAD',f,ls,core+[list(x) for x in ls],'tot',tot);sys.exit()
print('ALL OK',tot)
