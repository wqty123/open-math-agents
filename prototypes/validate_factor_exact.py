import sys,itertools
n=13
factors=[]
for r in range(n):factors.append([tuple(sorted(((r+i)%n,(r-i+n)%n))) for i in range(1,7)])

def parse(line):
 z=line.split();return [int(x) for x in z[2:]]
def bits(m):return [v for v in range(13) if m>>v&1]
def core_data(blocks):
 covered=set()
 for b in blocks:
  vs=bits(b)
  for x,y in itertools.combinations(vs,2):covered.add((x,y))
 pairs=[(i,j) for i in range(13) for j in range(i+1,13) if (i,j) not in covered]
 edges=[('L',i,b) for i,b in enumerate(blocks)]+[('P',i,p) for i,p in enumerate(pairs)]
 # line graph adjacency by shared vertex; large-large can intersect at most1 but still adjacent
 inc=[[] for _ in range(13)]
 for i,b in enumerate(blocks):
  for v in bits(b):inc[v].append(('L',i))
 for i,(u,v) in enumerate(pairs):
  inc[u].append(('P',i));inc[v].append(('P',i))
 adj=[set() for _ in edges]
 index={}
 for i,x in enumerate(edges):index[(x[0],x[1])]=i
 for vs in inc:
  for a in vs:
   for b in vs:
    if a!=b:
     ia=index[a];ib=index[b];adj[ia].add(ib);adj[ib].add(ia)
 alive=[True]*len(edges);deg=[len(x) for x in adj];stack=[i for i,d in enumerate(deg) if d<13]
 while stack:
  x=stack.pop()
  if not alive[x]:continue
  alive[x]=False
  for y in adj[x]:
   if alive[y]:
    deg[y]-=1
    if deg[y]==12:stack.append(y)
 corepairs={x[2] for i,x in enumerate(edges) if x[0]=='P' and alive[i]}
 return covered,pairs,corepairs

def forest(verts,edges):
 adj={v:set() for v in verts}
 for u,v in edges:
  if u in adj and v in adj:adj[u].add(v);adj[v].add(u)
 # degeneracy<=1 peel
 alive=set(verts);d={v:len(adj[v]) for v in verts};st=[v for v in verts if d[v]<=1]
 while st:
  x=st.pop()
  if x not in alive:continue
  alive.remove(x)
  for y in adj[x]:
   if y in alive:
    d[y]-=1
    if d[y]==1:st.append(y)
 return not alive

def validate(line,wline,verbose=False):
 blocks=parse(line);vals=list(map(int,wline.split()));k=vals[0];m=len(blocks);cols=vals[1:1+m];perm=vals[1+m:]
 if len(vals)!=1+m+k:return False,'len'
 # proper large coloring
 for i in range(m):
  if not 0<=cols[i]<k:return False,'colorrange'
  for j in range(i+1,m):
   if cols[i]==cols[j] and set(bits(blocks[i]))&set(bits(blocks[j])):return False,'badcolor'
 covered,pairs,corepairs=core_data(blocks)
 S=[set() for _ in range(k)]
 for b,c in zip(blocks,cols):S[c]|=set(bits(b))
 sel=[];selset=set();deg=[0]*13
 for c,r in enumerate(perm):
  seen=set()
  for e in factors[r]:
   if e in covered or e[0] in S[c] or e[1] in S[c]:continue
   # exact core requirement
   if e not in corepairs:return False,f'noncoresel{e}'
   if e[0] in seen or e[1] in seen:return False,'factor-not-matching'
   seen.add(e[0]);seen.add(e[1]);sel.append((e,c));selset.add(e);deg[e[0]]+=1;deg[e[1]]+=1
 # disjointness within each color automatic by factor check, but ensure cross-color duplicate impossible
 if len(selset)!=len(set(x for x,c in sel)):return False,'dupedge'
 coredeg={v:0 for v in range(13)}
 for u,v in corepairs:coredeg[u]+=1;coredeg[v]+=1
 resid={v:coredeg[v]-deg[v] for v in range(13)}
 if any(k+resid[v]>13 for v in range(13)):return False,'deg'
 sat=[v for v in range(13) if k+resid[v]==13]
 red=[]
 for e in corepairs:
  if e not in selset and e[0] in sat and e[1] in sat:red.append(e)
 if not forest(sat,red):return False,'forest'
 return True,('sat',len(sat),'sel',len(sel),'corepairs',len(corepairs))
if __name__=='__main__':
 lines=open(sys.argv[1]).read().strip().splitlines();wits=open(sys.argv[2]).read().strip().splitlines();bad=[]
 for z,(l,w) in enumerate(zip(lines,wits)):
  ok,info=validate(l,w)
  if not ok:bad.append((z,info))
 print('valid',len(lines)-len(bad),'of',len(lines),'bad',bad[:10])
