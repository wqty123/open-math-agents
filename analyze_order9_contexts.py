exec(open('/tmp/r2h2handoff/gen_sfdel1_standalone.py').read().split("if __name__")[0])
import networkx as nx
from collections import defaultdict,Counter

def decg6(line):
 s=line.strip();n=ord(s[0])-63;bits=[]
 for ch in s[1:]:
  v=ord(ch)-63;bits += [(v>>k)&1 for k in range(5,-1,-1)]
 a=[0]*n;z=0
 for j in range(1,n):
  for i in range(j):
   if bits[z]:a[i]|=1<<j;a[j]|=1<<i
   z+=1
 return a

def nxg(a):
 g=nx.Graph();g.add_nodes_from(range(len(a)))
 for i in range(len(a)):
  for j in range(i+1,len(a)):
   if a[i]>>j&1:g.add_edge(i,j)
 return g
rowsin=load_rows('/tmp/r2h2handoff/critical_filter_cert.bin')
cat=[decg6(x) for x in open('/tmp/r2h2handoff/exactcrit_n9_r5.graph6')]
catnx=[nxg(a) for a in cat]
contexts=defaultdict(list)
for ri,ms in enumerate(rowsin):
 if len(ms)!=10:continue
 gg=adjG(ms);hh=compH(gg);cs=comps(hh)
 if sorted(len(c) for c in cs)!=[1,9]:continue
 big=next(c for c in cs if len(c)==9);small=next(c for c in cs if len(c)==1)[0]
 a=compH(induced(gg,big));gnx=nxg(a);hit=None
 for i,h in enumerate(catnx):
  if nx.is_isomorphic(gnx,h):hit=i;break
 union=0
 for m in ms:union|=m
 contexts[(hit,ms[small].bit_count())].append({'row':ri,'support':union.bit_count()})
print('context type counts')
for s in [3,4]:
 ids=sorted(ix for ix,z in contexts if z==s)
 print('s',s,'types',len(ids),'occ',sum(len(contexts[(ix,s)]) for ix in ids),'supportdist',Counter((ix,x['support']) for ix in ids for x in contexts[(ix,s)]).most_common(0) and '')
 for ix in ids:
  print(ix,'occ',len(contexts[(ix,s)]),'support',sorted(Counter(x['support'] for x in contexts[(ix,s)]).items()))
print('overlap',sorted(set(ix for ix,z in contexts if z==3)&set(ix for ix,z in contexts if z==4)))
