import json,sys

def data(ms):
 sets=[set(v for v in range(13) if m>>v&1) for m in ms]
 sup=sorted(set().union(*sets));rep={v:sum(v in B for B in sets) for v in sup}
 share={v:set() for v in sup}
 for B in sets:
  for x in B:
   for y in B:
    if x!=y:share[x].add(y)
 pd={v:12-len(share[v]) for v in sup}
 adj={x:set(y for y in sup if y!=x and y not in share[x]) for x in sup}
 return sets,sup,rep,pd,adj

def verify(row, coloring, edges):
 ms=list(map(int,row.split()[2:]));sets,sup,rep,pd,adj=data(ms)
 if len(coloring)!=len(sets):return False,'coloring length'
 for i in range(len(sets)):
  for j in range(i+1,len(sets)):
   if sets[i]&sets[j] and coloring[i]==coloring[j]:return False,('largecolor',i,j)
 forb=[set() for _ in range(13)]
 for bi,S in enumerate(sets):
  for x in S:forb[x].add(coloring[bi])
 deg=[0]*13
 for e in edges:
  u,v,c=e['u'],e['v'],e['color']
  if u==v or v not in adj[u]:return False,('nonpair',u,v)
  if c in forb[u] or c in forb[v]:return False,('forbidden',u,v,c)
  deg[u]+=1;deg[v]+=1
 for v in range(13):
  if rep.get(v)==1:
   if deg[v]!=3:return False,('degA',v,deg[v])
  elif rep.get(v)==2:
   if deg[v]!=1:return False,('degB',v,deg[v])
  elif deg[v]>1:return False,('deglow',v,deg[v])
 for v in range(13):
  cs=[e['color'] for e in edges if e['u']==v or e['v']==v]
  if len(cs)!=len(set(cs)):return False,('repeat',v,cs)
 return True,'ok'

x=json.load(open(sys.argv[1] if len(sys.argv)>1 else '/home/ubuntu/attachments/48bb81f1-a68f-4db7-88b8-d10f387f13b0/q3_exception_witnesses.json'))
for z in x:
 print(z['row'],verify(z['row'],z['coloring'],z['edges']))
