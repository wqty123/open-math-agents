import itertools,collections,sys
# round-robin near factorization for odd 13: round r leaves vertex r idle
F=[]
for r in range(13):
 ed=[]
 for d in range(1,7):
  a=(r+d)%13;b=(r-d)%13
  ed.append(tuple(sorted((a,b))))
 F.append(ed)
print('round sizes',set(map(len,F)),'unique pairs',len(set(sum(F,[]))))
# partner distinct check
print('partner coverage ok',all(len(set((y if x==v else x) for x,y in sum(F,[]) if x==v or y==v))==12 for v in range(13)))

def analyze(blocks,colors,rounds):
 k=5;m=len(blocks);S=[set() for _ in range(k)]
 for b,c in zip(blocks,colors):S[c]|=set(b)
 cov=set()
 for b in blocks:
  for x,y in itertools.combinations(sorted(b),2):cov.add((x,y))
 selected=[]
 for c,r in enumerate(rounds):
  for e in F[r]:
   if e in cov:continue
   if e[0] in S[c] or e[1] in S[c]:continue
   selected.append((c,e))
 res=[0]*13
 for c,e in selected:res[e[0]]+=1;res[e[1]]+=1
 # initial uncovered pair degree
 pd=[0]*13
 for x,y in itertools.combinations(range(13),2):
  if (x,y) not in cov:pd[x]+=1;pd[y]+=1
 # selected edges are unique pair completion edges, residual subtract incidence
 rem=[pd[v]-res[v] for v in range(13)]
 sat=[v for v in range(13) if rem[v]==8]
 # induced saturated residual graph; forest test
 adj={v:set() for v in sat}
 for c,e in selected: pass
 # all residual pair edges excluding selected
 selpair={e for c,e in selected}
 for x,y in itertools.combinations(sat,2):
  if (x,y) not in cov and (x,y) not in selpair:adj[x].add(y);adj[y].add(x)
 # acyclicity iterative leaf removal
 seen=set();cyc=False
 for st in sat:
  if st in seen:continue
  # dfs cycle detect
  stack=[(st,None)];comp=set()
  while stack:
   v,p=stack.pop()
   if v in comp:
    cyc=True;continue
   comp.add(v)
   for u in adj[v]:
    if u!=p:stack.append((u,v))
  seen|=comp
 return max(rem),len(sat),sat,sum(len(adj[v]) for v in sat)//2,not cyc,rem,res,selected

def colorings(blocks,k=5,limit=100):
 m=len(blocks);adj=[set() for _ in range(m)]
 for i in range(m):
  for q in range(i+1,m):
   if set(blocks[i])&set(blocks[q]):adj[i].add(q);adj[q].add(i)
 order=sorted(range(m),key=lambda x:-len(adj[x]));out=[]
 def bt(pos,col):
  if len(out)>=limit:return
  if pos==m:
   if len(set(col))==k:out.append(col.copy())
   return
  v=order[pos]
  for c in range(k):
   if all(col[u]!=c for u in adj[v]):
    nc=col.copy();nc[v]=c;bt(pos+1,nc)
 bt(0,[-1]*m);return out

def solve(blocks,limitcol=20):
 best=None
 perms=list(itertools.permutations(range(13),5))
 for ci,col in enumerate(colorings(blocks,5,limitcol)):
  for rounds in perms:
   z=analyze(blocks,col,rounds)
   score=(z[0],z[1])
   if best is None or score<best[0]:best=(score,col,rounds,z)
   if z[0]<=8 and z[4]:return col,rounds,z
 return None,None,best

if __name__=='__main__':
 B=[[0,1,2],[0,3,4],[5,6,7],[0,8,9],[0,5,10],[0,6,11]]
 print('severe example search')
 c,r,z=solve(B,5)
 print('found',c,r,z[:6] if z else None)
 print('best',z if z else 'no')
