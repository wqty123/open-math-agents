from itertools import combinations, permutations
from collections import Counter
V=range(7)
pairs=[tuple(x) for x in combinations(V,2)]
pairbit={p:1<<i for i,p in enumerate(pairs)}
full=(1<<21)-1
subs=[]
for r in range(2,8):
 for ss in combinations(V,r):
  ss=set(ss);bm=0
  for a,b in combinations(sorted(ss),2):bm|=pairbit[(a,b)]
  subs.append((frozenset(ss),bm,r))
opts_by_pair={p:[] for p in pairs}
for p in pairs:
 for ss,bm,r in subs:
  if p[0] in ss and p[1] in ss:opts_by_pair[p].append((ss,bm,r))
count=0;designs=[]
def gen(cov=0,chosen=(),depth=0):
 global count,designs
 if cov==full:
  count+=1;designs.append(frozenset(chosen));return
 # prune incidence upper5 and cover capacity: for each vertex current incidences<=5 and potential pair coverage exact possible crudely
 inc=[0]*7
 for q in chosen:
  for i in q:inc[i]+=1
 if max(inc)>5:return
 for pi,p in enumerate(pairs):
  if not cov>>pi&1:break
 for ss,bm,r in opts_by_pair[p]:
  if bm&cov:continue
  # incidence after <=5
  if any(inc[i]+1>5 for i in ss):continue
  gen(cov|bm,chosen+(ss,),depth+1)
gen()
print('labeled complete designs passing incidence<=5',count)
# completion filter original sizes/cost/support/fillers
def cost(s):return s*(s-1)//2-1
raw=[]
for P in designs:
 d=[sum(i in q for q in P) for i in V]
 # every pair coverage implies sum_{q ni i}(|q|-1)=6 automatically
 opts=[]
 ok=True
 for x in d:
  z=list(range(max(0,3-x),5-x+1))
  if not z:ok=False;break
  opts.append(z)
 if not ok:continue
 def rec(i,pp):
  if i==7:
   ss=[d[j]+pp[j] for j in V];C=sum(cost(x) for x in ss)
   if C>23:return
   sup=len(P)+sum(pp)
   if sup>13:return
   raw.append((P,tuple(pp),ss,C,sup,d));return
  for x in opts[i]:rec(i+1,pp+[x])
 rec(0,[])
print('raw design+private labeled solutions',len(raw))
print('sizecomp',Counter(tuple(sorted(x[2])) for x in raw))
print('design sizes',Counter(tuple(sorted(len(q) for q in x[0])) for x in raw))
print('support',Counter(x[4] for x in raw),'cost',Counter(x[3] for x in raw))
# canonicalize only solutions under S7
def permute_design(P,perm):return frozenset(frozenset(perm[x] for x in q) for q in P)
def permute_private(p,perm):
 z=[0]*7
 for i,x in enumerate(p):z[perm[i]]=x
 return tuple(z)
def canon_dp(P,p):
 best=None
 for perm in permutations(range(7)):
  q=tuple(sorted(tuple(sorted(x)) for x in permute_design(P,perm)))
  z=permute_private(p,perm);val=(q,z)
  if best is None or val<best:best=val
 return best
solkeys={}
for P,p,ss,C,sup,d in raw:solkeys.setdefault(canon_dp(P,p),(P,p,ss,C,sup,d))
print('unlabeled solutions',len(solkeys))
print('unlabeled sizecomp',Counter(tuple(sorted(v[2])) for v in solkeys.values()))
print('unlabeled supportcost',Counter((v[4],v[3]) for v in solkeys.values()))
for i,(key,v) in enumerate(sorted(solkeys.items())):
 P,p,ss,C,sup,d=v
 print(i,'sizes',ss,'cost',C,'sup',sup,'priv',p,'incid',d,'design',sorted((sorted(q) for q in P)))
