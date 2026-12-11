# automorphism counts for first100 canonical depth11/support13 reference rows
import networkx as nx, time
from collections import Counter
rows=[]
for line in open('/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt'):
 p=line.split()
 if p[1]=='1fff':rows.append([int(x) for x in p[2:13]])
 if len(rows)>=100:break
out=[];t0=time.time()
for idx,ms in enumerate(rows):
 tri=[[v for v in range(13) if m>>v&1] for m in ms]
 G=nx.Graph()
 for v in range(13):G.add_node(('v',v),kind='v')
 for i,T in enumerate(tri):
  G.add_node(('b',i),kind='b')
  for v in T:G.add_edge(('v',v),('b',i))
 gm=nx.algorithms.isomorphism.GraphMatcher(G,G,node_match=lambda a,b:a.get('kind')==b.get('kind'))
 autos=set()
 for iso in gm.isomorphisms_iter():autos.add(tuple(iso[('v',v)][1] for v in range(13)))
 out.append((idx,len(autos)))
 print(idx,len(autos),flush=True)
print('summary',Counter(n for i,n in out),'seconds',time.time()-t0)
