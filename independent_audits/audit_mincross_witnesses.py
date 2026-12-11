# independently infer and audit loop/cross anchors for CP-SAT mincross witnesses
rows=[[[0,1,2],[0,3,4],[1,5,6],[3,7,8],[5,9,10],[0,7,11],[4,8,11],[0,6,9],[0,10,12],[2,5,12],[3,5,11]],[[0,1,2],[0,3,4],[1,5,6],[3,7,8],[5,9,10],[0,7,11],[4,8,11],[0,6,9],[0,10,12],[2,5,12],[1,9,12]],[[0,1,2],[0,3,4],[1,5,6],[2,3,7],[5,8,9],[6,8,10],[0,7,11],[5,10,12],[3,9,11],[4,7,12],[2,4,11]]]
xs=[[0,11,12,5,10,4,1,7,9,2,3,6,8],[10,6,2,11,12,8,4,9,0,7,1,3,5],[8,0,4,2,9,7,1,10,6,5,11,12,3]]
for ri,(tri,x) in enumerate(zip(rows,xs)):
 cov=[set() for _ in range(13)]
 for T in tri:
  for a in T:
   for b in T:
    if a!=b:cov[a].add(b)
 print('row',ri,'injective',len(set(x))==13)
 bad=[]
 for bi,T in enumerate(tri):
  loops=[];cross=[]
  for z in T:
   a,b=[u for u in T if u!=z]
   if (x[a]+x[b]-2*x[z])%13==0:loops.append(('loop',z))
   for w in sorted(cov[z]-set(T)):
    if (x[a]+x[b]-x[z]-x[w])%13==0:cross.append(('cross',z,w))
  print(' block',bi,T,'loops',loops,'cross',cross)
  if not loops and not cross:bad.append(bi)
 print('blocks without loop',sum(1 for i,T in enumerate(tri) if not any((x[[u for u in T if u!=z][0]]+x[[u for u in T if u!=z][1]]-2*x[z])%13==0 for z in T)),'bad',bad)
