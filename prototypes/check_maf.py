import itertools,sys
from ortools.sat.python import cp_model
sys.path.insert(0,'/home/ubuntu')
from filter_critical import parse,full_edges

def core_edges(blocks,n=13,kcore=13):
 edges,nb=full_edges(blocks,n)
 adj=[set() for _ in edges]
 sets=[set(x) for x in edges]
 for i in range(len(edges)):
  for j in range(i+1,len(edges)):
   if sets[i]&sets[j]:adj[i].add(j);adj[j].add(i)
 alive=[True]*len(edges);deg=[len(x) for x in adj];stack=[i for i in range(len(edges)) if deg[i]<kcore]
 while stack:
  i=stack.pop()
  if not alive[i]:continue
  alive[i]=False
  for j in adj[i]:
   if alive[j]:
    deg[j]-=1
    if deg[j]==kcore-1:stack.append(j)
 core=[i for i in range(len(edges)) if alive[i]]
 return edges,nb,core

def large_chrom(blocks):
 m=len(blocks);adj=[set() for _ in blocks]
 for i in range(m):
  for j in range(i+1,m):
   if set(blocks[i])&set(blocks[j]):adj[i].add(j);adj[j].add(i)
 def can(K):
  col=[-1]*m
  def bt(z):
   if z==m:return True
   # simple order input; small
   used={col[j] for j in adj[z] if col[j]>=0}
   for c in range(K):
    if c not in used:
     col[z]=c
     if bt(z+1):return True
   col[z]=-1;return False
  return bt(0)
 for k in range(1,m+1):
  if can(k):return k

def cycles_in_graph(verts,edges):
 # return one cycle as edge list in simple undirected graph, or []
 adj={v:[] for v in verts}
 for ei,(u,v) in enumerate(edges):
  if u in adj and v in adj:adj[u].append((v,ei));adj[v].append((u,ei))
 state={};parent={};pedge={};found=[]
 def dfs(u,pu):
  if found:return
  state[u]=1
  for v,ei in adj[u]:
   if found:return
   if v==pu:continue
   if state.get(v)==1:
    # backtrack u to v
    cyc=[];x=u
    while x!=v and x in parent:
     cyc.append(pedge[x]);x=parent[x]
    cyc.append(ei);found.extend(cyc);return
   if state.get(v,0)==0:
    parent[v]=u;pedge[v]=ei;dfs(v,u)
  state[u]=2
 for v in verts:
  if state.get(v,0)==0:dfs(v,None)
  if found:break
 return found

def has_maf(blocks,n=13,time_limit=5,verbose=False):
 edges,nb,core=core_edges(blocks,n)
 if not core or any(i not in core for i in range(nb)):
  return False,'no-critical-core',{}
 coreset=set(core)
 pair_edges=[]
 for idx in core:
  e=edges[idx]
  if len(e)==2:pair_edges.append(tuple(sorted(e)))
 pair_index={e:i for i,e in enumerate(pair_edges)}
 # large blocks are first nb edges; all in core
 m=nb;chi=large_chrom(blocks)
 blocksets=[set(b) for b in blocks]
 pairdeg=[0]*n
 for e in pair_edges:
  pairdeg[e[0]]+=1;pairdeg[e[1]]+=1
 for k in range(chi,m+1):
  if k>13:break
  model=cp_model.CpModel()
  eq={(a,c):model.NewBoolVar(f'eq_{a}_{c}') for a in range(m) for c in range(k)}
  for a in range(m):
   model.Add(sum(eq[a,c] for c in range(k))==1)
  for a in range(m):
   for b in range(a+1,m):
    if blocksets[a]&blocksets[b]:
     for c in range(k):model.Add(eq[a,c]+eq[b,c]<=1)
  x={(ei,c):model.NewBoolVar(f'x_{ei}_{c}') for ei in range(len(pair_edges)) for c in range(k)}
  for ei in range(len(pair_edges)):
   model.Add(sum(x[ei,c] for c in range(k))<=1)
  # matching per color at each vertex
  inc=[[] for _ in range(n)]
  for ei,e in enumerate(pair_edges):
   inc[e[0]].append(ei);inc[e[1]].append(ei)
  for v in range(n):
   for c in range(k):
    model.Add(sum(x[ei,c] for ei in inc[v])<=1)
  # compatibility with same-color large blocks
  for ei,e in enumerate(pair_edges):
   es=set(e)
   for a,b in enumerate(blocks):
    if es&blocksets[a]:
     for c in range(k):model.Add(x[ei,c]+eq[a,c]<=1)
  res=[];resedge=[];sat=[]
  for v in range(n):
   rv=model.NewIntVar(0,n,f'res{v}');res.append(rv)
   model.Add(rv==pairdeg[v]-sum(x[ei,c] for ei in inc[v] for c in range(k)))
   model.Add(k+rv<=13)
   sv=model.NewBoolVar(f'sat{v}');sat.append(sv)
   model.Add(k+rv==13).OnlyEnforceIf(sv)
   model.Add(k+rv!=13).OnlyEnforceIf(sv.Not())
  for ei in range(len(pair_edges)):
   rb=model.NewBoolVar(f'rese{ei}');resedge.append(rb)
   model.Add(sum(x[ei,c] for c in range(k))==0).OnlyEnforceIf(rb)
   model.Add(sum(x[ei,c] for c in range(k))==1).OnlyEnforceIf(rb.Not())
  solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=time_limit;solver.parameters.num_workers=1
  iterations=0
  while True:
   iterations+=1
   rc=solver.Solve(model)
   if rc not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
    break
   # inspect saturated induced residual forest
   S=[v for v in range(n) if solver.Value(sat[v])]
   redges=[];rei=[]
   for ei,e in enumerate(pair_edges):
    if solver.Value(resedge[ei]) and e[0] in S and e[1] in S:
     rei.append(ei);redges.append(e)
   cyc=cycles_in_graph(S,redges)
   if not cyc:
    return True,f'k{k}-iter{iterations}',{'k':k,'iters':iterations,'core':len(core),'edges':len(edges)}
   # block this cycle: not(all residual edges in cycle and all endpoints saturated)
   lits=[]
   cyc_edges=[redges[ii] for ii in cyc]
   cyc_rei=[rei[ii] for ii in cyc]
   for ii in cyc:
    lits.append(resedge[rei[ii]].Not())
   for v in set(sum(([u,w] for u,w in cyc_edges),[])):
    lits.append(sat[v].Not())
   model.AddBoolOr(lits)
   if iterations>100:break
  if verbose:print('k',k,'no/blocked rc',solver.StatusName(rc),'iter',iterations)
 return False,'no-maf-found',{'core':len(core),'edges':len(edges)}

if __name__=='__main__':
 line=open(sys.argv[1]).readline();blocks=parse(line)
 print('blocks',blocks)
 print(has_maf(blocks,verbose=True))
