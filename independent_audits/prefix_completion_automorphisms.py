# automorphism counts of the 62 linearly compatible completions of common prefix
import networkx as nx
from collections import Counter
ms=[7,25,98,392,1568,2177,2320,577,5121,4132]
base=[[v for v in range(13) if m>>v&1] for m in ms]
covered=set()
for T in base:
 for i in range(3):
  for j in range(i+1,3):covered.add(tuple(sorted((T[i],T[j]))))
cand=set()
for a in range(13):
 for b in range(a+1,13):
  if (a,b) in covered:continue
  for z in range(13):
   if z in (a,b):continue
   if tuple(sorted((a,z))) in covered or tuple(sorted((b,z))) in covered:continue
   cand.add(tuple(sorted((a,b,z))))
hard={(1,9,12),(2,6,10),(3,5,11),(4,5,7)}
def autcount(tri):
 G=nx.Graph()
 for v in range(13):G.add_node(('v',v),kind='v')
 for i,T in enumerate(tri):
  G.add_node(('b',i),kind='b')
  for v in T:G.add_edge(('v',v),('b',i))
 gm=nx.algorithms.isomorphism.GraphMatcher(G,G,node_match=lambda a,b:a.get('kind')==b.get('kind'))
 autos=set()
 for iso in gm.isomorphisms_iter():autos.add(tuple(iso[('v',v)][1] for v in range(13)))
 return len(autos)
out=[]
for T in sorted(cand):
 n=autcount(base+[list(T)]);out.append((T,n,T in hard))
 print(T,n,'HARD' if T in hard else '')
print('all dist',Counter(n for T,n,h in out),'hard dist',Counter(n for T,n,h in out if h),'feas dist',Counter(n for T,n,h in out if not h))
