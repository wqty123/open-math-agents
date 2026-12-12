import itertools,struct,os
blocks=[m for m in range(64) if m.bit_count()>=2];pos={m:i for i,m in enumerate(blocks)}
# parse raw masks nodes
data=open('/home/ubuntu/pbd6_sat_nodes.bin','rb').read();i=0;raw=[]
while i<len(data):
 d=data[i];i+=1;ms=list(data[i:i+d]);i+=d;raw.append(ms)
# pairmask for stream consumption exactly verifier
pi={};q=0
for x in range(6):
 for y in range(x+1,6):pi[(x,y)]=q;q+=1
def pairmask(m):
 vs=[i for i in range(6) if m>>i&1];z=0
 for ii,x in enumerate(vs):
  for y in vs[ii+1:]:z|=1<<pi[(x,y)]
 return z
pm=[pairmask(m) for m in blocks]
nodes=[tuple(pos[x] for x in ms) for ms in raw]
eb=open('/home/ubuntu/pbd6_sat_edges.bin','rb').read();ep=0;groups=[];attempts=0
for t in nodes:
 used=0
 for x in t:used|=pm[x]
 g=[]
 for a in range(len(blocks)):
  if a in t or used&pm[a]:continue
  target,wg=struct.unpack_from('<HH',eb,ep);ep+=4;attempts+=1
  g.append((target,wg))
 groups.append(g)
assert ep==len(eb) and attempts==4356
# lexicographic permutations packed 5 bits/position matching Lean pos
perms=[]
for p in itertools.permutations(range(6)):
 w=sum(v<<(5*i) for i,v in enumerate(p))
 perms.append(w)
# validate python action agreement
def image(mask,p):
 z=0
 for v in range(6):
  if mask>>v&1:z|=1<<p[v]
 return z
for t,g in zip(nodes,groups):
 used=0
 for x in t:used|=pm[x]
 gg=iter(g)
 for a in range(len(blocks)):
  if a in t or used&pm[a]:continue
  target,wg=next(gg)
  child=tuple(sorted(t+(a,)))
  im=[image(blocks[x],list(itertools.permutations(range(6)))[wg]) for x in child]
  ct=tuple(sorted(pos[x] for x in im))
  assert ct==nodes[target]
# emit compact-ish Lean
out=[]
out.append('import Mathlib\n\nset_option maxRecDepth 100000\n\nnamespace E19PBD6Data\n\n')
def fmt_list(xs): return '['+', '.join(map(str,xs))+']'
# Keep the empty root outside the large tail literal so the root endpoint reduces immediately.
out.append('def nodesTail : List (List ℕ) :=\n  ['+',\n   '.join(fmt_list(t) for t in raw[1:])+']\n\n')
out.append('def nodes : List (List ℕ) := [] :: nodesTail\n\n')
out.append('def edges : List (List (ℕ × ℕ)) :=\n  ['+',\n   '.join('['+', '.join(f'({a},{b})' for a,b in g)+']' for g in groups)+']\n\n')
out.append('def perms : List ℕ :=\n  [\n')
for i in range(0,len(perms),24):
    out.append('    '+', '.join(map(str,perms[i:i+24]))+',\n')
out.append('  ]\n\n')
out.append('def exactIndices : List ℕ := [15, 19, 68, 85, 249, 323, 361, 383, 557, 591]\n\nend E19PBD6Data\n')
path='/home/ubuntu/workproof/mathlib_bridge_3e033b01/mathlib_bridge/E19m/PBD6Data.lean'
open(path,'w').write(''.join(out).replace(',\n  ]','\n  ]'))
print(path,os.path.getsize(path),'nodes',len(raw),'edgesgroups',len(groups),'attempts',attempts,'perms',len(perms),'permed bytes unique used',len(set(w for g in groups for _,w in g)))
