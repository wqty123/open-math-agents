# test generalized safe-list colorability for the three mincross witnesses
rows=[[[0,1,2],[0,3,4],[1,5,6],[3,7,8],[5,9,10],[0,7,11],[4,8,11],[0,6,9],[0,10,12],[2,5,12],[3,5,11]],[[0,1,2],[0,3,4],[1,5,6],[3,7,8],[5,9,10],[0,7,11],[4,8,11],[0,6,9],[0,10,12],[2,5,12],[1,9,12]],[[0,1,2],[0,3,4],[1,5,6],[2,3,7],[5,8,9],[6,8,10],[0,7,11],[5,10,12],[3,9,11],[4,7,12],[2,4,11]]]
xs=[[0,11,12,5,10,4,1,7,9,2,3,6,8],[10,6,2,11,12,8,4,9,0,7,1,3,5],[8,0,4,2,9,7,1,10,6,5,11,12,3]]
for ri,(tri,x) in enumerate(zip(rows,xs)):
 inv={a:v for v,a in enumerate(x)}
 cov=[set() for _ in range(13)]
 for T in tri:
  for a in T:
   for b in T:
    if a!=b:cov[a].add(b)
 lists=[]
 for T in tri:
  ls=[]
  for c in range(13):
   ok=True
   for v in T:
    pv=inv[(c-x[v])%13]
    if pv!=v and pv not in cov[v]:ok=False;break
   if ok:ls.append(c)
  lists.append(ls)
 assign=[None]*11
 def bt():
  if all(z is not None for z in assign):return True
  best=None;opts=None
  for i in range(11):
   if assign[i] is not None:continue
   oo=[]
   for c in lists[i]:
    if all(assign[j] is None or not(set(tri[i])&set(tri[j])) or assign[j]!=c for j in range(11)):oo.append(c)
   if opts is None or len(oo)<len(opts):best,opts=i,oo
  if not opts:return False
  for c in opts:
   assign[best]=c
   if bt():return True
  assign[best]=None;return False
 ok=bt()
 print('row',ri,'listsizes',[len(z) for z in lists],'lists',lists,'colorable',ok,'assign',assign if ok else None)
