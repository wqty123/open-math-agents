from itertools import combinations
exec(open('/tmp/r2h2handoff/verify_geo_witnesses.py').read().split('bad=[];total=0')[0])
for gs in ['H??_g[w','H@GO_[M']:
 n=9;h=decg6(gs);g=[0]*n
 for i in range(n):
  for j in range(n):
   if i!=j and not(h[i]>>j&1):g[i]|=1<<j
 print('graph',gs,'exactcritH',exactcrit(h,n),'Gedges',sum(x.bit_count() for x in g)//2)
 cliques=[]
 for z in range(2,6):
  for vs in combinations(range(n),z):
   if all(g[a]>>b&1 for ii,a in enumerate(vs) for b in vs[ii+1:]):
    m=sum(1<<x for x in vs);cliques.append((m,vs))
 edges=[(i,j) for i in range(n) for j in range(i+1,n) if g[i]>>j&1]
 epos={e:i for i,e in enumerate(edges)}
 print(' cliques',len(cliques),'bysize',{z:sum(1 for m,v in cliques if len(v)==z) for z in range(2,6)})
 def exact_covers(cap):
  out=[]
  def rec(cov,inc,cur):
   if cov==(1<<len(edges))-1:out.append(tuple(sorted(cur)));return
   # choose uncovered edge with fewest available cliques
   best=None;bestopts=None
   for ei,(a,b) in enumerate(edges):
    if cov>>ei&1:continue
    opts=[]
    for ci,(m,vs) in enumerate(cliques):
     if not(a in vs and b in vs):continue
     if any(inc[v]>=cap[v] for v in vs):continue
     mm=0;ok=True
     for ii,x in enumerate(vs):
      for y in vs[ii+1:]:
       k=epos[(min(x,y),max(x,y))]
       if cov>>k&1:ok=False;break
       mm|=1<<k
      if not ok:break
     if ok:opts.append((ci,mm,vs))
    if bestopts is None or len(opts)<len(bestopts):best=ei;bestopts=opts
   if not bestopts:return
   for ci,mm,vs in bestopts:
    inc2=inc[:]
    for v in vs:inc2[v]+=1
    rec(cov|mm,inc2,cur+[ci])
  rec(0,[0]*n,[])
  return out
 assignments={'all3':[[3]*n]}
 aa=[]
 for hi in range(n):
  cap=[3]*n;cap[hi]=4;aa.append(cap)
 assignments['one4']=aa
 for name,capslist in assignments.items():
  total=0;supp={};qdist={}
  for cap in capslist:
   cov=exact_covers(cap);total+=len(cov)
   for c in cov:
    qdist[len(c)]=qdist.get(len(c),0)+1
    pt=0;blocks=[0]*n
    for ci in c:
     m,vs=cliques[ci]
     for v in vs:blocks[v]|=1<<pt
     pt+=1
    for v in range(n):
     while blocks[v].bit_count()<cap[v]:blocks[v]|=1<<pt;pt+=1
    supp[pt]=supp.get(pt,0)+1
  print(' ',name,'covers',total,'qdist',qdist,'supportdist',supp)
