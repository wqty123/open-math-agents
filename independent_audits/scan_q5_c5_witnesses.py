exec(open('/tmp/canonical_local.py').read())
import itertools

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

def witness_q5(bs,adj,rep,A,forb):
 if len(A)!=5:return None
 B=sorted(v for v in range(13) if rep[v]==2);L=sorted(v for v in range(13) if rep[v]>2)
 cand=B+L
 a0=A[0];rest0=[a for a in A if a!=a0];seenreverse=set()
 for tail in itertools.permutations(rest0):
  perm=(a0,)+tail
  rev=(a0,)+tuple(reversed(tail))
  if perm in seenreverse:continue
  seenreverse.add(rev)
  if not all(perm[(i+1)%5] in adj[perm[i]] for i in range(5)):continue
  coreedges=[(perm[i],perm[(i+1)%5]) for i in range(5)]
  # choose positions of the two B vertices, then distinct low fillers in remaining positions
  for posb in itertools.permutations(range(5),2):
   if not all(perm[posb[i]] in adj[B[i]] for i in range(2)):continue
   freepos=[i for i in range(5) if i not in posb]
   for lows in itertools.permutations(L,3):
    leaf=[None]*5;leaf[posb[0]]=B[0];leaf[posb[1]]=B[1]
    for pos,x in zip(freepos,lows):leaf[pos]=x
    if not all(a in adj[x] for a,x in zip(perm,leaf)):continue
    col=cycle_edge_coloring(list(perm),list(leaf),coreedges,forb)
    if col:
     return {'branch':'q5-c5','Aorder':list(perm),'core':coreedges,'leaves':list(zip(perm,leaf)),'internal':[],'internalcolors':[],'edgecolors':col[0],'leafwidths':[len(avail(forb,a,x)) for a,x in zip(perm,leaf)]}
 return None

def find_q5(bs,adj,rep,A,limit=30):
 for ci,col in enumerate(rand_colorings(bs,limit=limit,seed=23)):
  forb=forbidding(bs,col);w=witness_q5(bs,adj,rep,A,forb)
  if w:
   w['colorindex']=ci;w['largecoloring']=[col[i] for i in range(len(bs))]
   return w
 return None

rowms=[
[7,25,224,290,74,545,1042,52,2128,2088,4161],
[7,25,224,770,289,1058,2312,4136,74,577,324],
[7,25,224,290,74,545,1042,2088,592,52,4161],
[7,25,224,290,74,545,1544,2624,4161,4610,44],
[7,25,224,290,74,545,3074,1544,1072,4136,1089],
[7,25,224,289,42,577,1153,2114,4226,1096,2184],
[7,25,224,289,42,577,1568,386,2562,648,4225],
[7,25,224,290,577,1090,522,2066,4136,2120,2081],
[7,25,42,84,385,194,784,1089,328,2066,4354],
[7,25,224,289,42,577,1153,2114,392,642,4168],
]
rows=[]
for ms in rowms:
 sets,sup,rep,pd,adj=data(ms)
 hi=[v for v in sup if pd[v]>=8];A=[v for v in sup if rep[v]==1]
 rows.append((ms,sets,sup,rep,pd,adj,A,len(hi)))
print('rows',len(rows))
for k,(ms,sets,sup,rep,pd,adj,A,h) in enumerate(rows,1):
 w=find_q5(sets,adj,rep,A,limit=10)
 if not w:print(k,'FAIL')
 else:
  ok,msg=verify_cycle_witness(sets,rep,adj,w)
  print(k,'h',h,'ok',ok,msg,'ci',w['colorindex'],'leafwidths',w['leafwidths'],'Aorder',w['Aorder'],'leaves',w['leaves'])
