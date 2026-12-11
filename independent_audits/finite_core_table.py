import itertools

def analyze(f):
 Ls=[[c for c in range(5) if c not in {f[i],f[j]}] for i,j in [(0,1),(0,2),(1,2)]]
 cols=[x for x in itertools.product(*Ls) if x[0]!=x[1] and x[0]!=x[2] and x[1]!=x[2]]
 choices=[list(itertools.combinations([c for c in range(5) if c!=f[i]],2)) for i in range(3)]
 lts=list(itertools.product(*choices))
 def covers(col,lt):
  pairs=[{col[0],col[1]},{col[0],col[2]},{col[1],col[2]}]
  return all(set(lt[i])!=pairs[i] for i in range(3))
 cover=[{z for z,lt in enumerate(lts) if covers(col,lt)} for col in cols]
 U=set(range(len(lts)))
 for k in range(1,8):
  sols=[]
  for inds in itertools.combinations(range(len(cols)),k):
   if set().union(*(cover[i] for i in inds))==U:sols.append(inds)
   if len(sols)>=1:break
  if sols:
   return cols,[cols[i] for i in sols[0]],k,len(lts)
 return cols,[],999,len(lts)
for f in [(0,0,0),(0,0,1),(0,1,2)]:
 cols,sol,k,n=analyze(f)
 print('f',f,'corecols',len(cols),'leafcases',n,'mink',k,'sol',sol)
