from itertools import combinations, permutations
from collections import Counter,defaultdict
V=range(6)
pairs=[tuple(x) for x in combinations(V,2)]
pairbit={p:1<<i for i,p in enumerate(pairs)}
full=(1<<15)-1
# subsets of [6] size>=2 and their covered pair bitmasks
subs=[]
for r in range(2,7):
 for ss in combinations(V,r):
  ss=set(ss);bm=0
  for a,b in combinations(sorted(ss),2):bm|=pairbit[(a,b)]
  subs.append((frozenset(ss),bm))

def gen_pbd(cov=0,chosen=()):
 if cov==full:
  yield frozenset(chosen);return
 # first uncovered pair
 for pi,(a,b) in enumerate(pairs):
  if not cov>>pi&1: break
 opts=[]
 for ss,bm in subs:
  if a in ss and b in ss and not (bm&cov):opts.append((ss,bm))
 # deterministic but all
 for ss,bm in opts:
  yield from gen_pbd(cov|bm,chosen+(ss,))

def permute_design(P,perm):
 # perm image of old vertex x
 return frozenset(frozenset(perm[x] for x in q) for q in P)

def canon_design(P):
 return min(tuple(sorted(tuple(sorted(q)) for q in permute_design(P,perm))) for perm in permutations(range(6)))

def permute_private(p,perm):
 # p indexed old labels -> tuple images
 z=[0]*6
 for i,x in enumerate(p):z[perm[i]]=x
 return tuple(z)

def canon_dp(P,p):
 best=None
 for perm in permutations(range(6)):
  q=tuple(sorted(tuple(sorted(x)) for x in permute_design(P,perm)))
  z=permute_private(p,perm)
  val=(q,z)
  if best is None or val<best:best=val
 return best

def cost(s):return s*(s-1)//2-1
D={}
for P in gen_pbd():
 c=canon_design(P)
 D.setdefault(c,P)
print('unlabeled PBD6 designs',len(D),'labeled estimate?')
# size distribution of number of blocks in design
print('design block count dist',Counter(len(P) for P in D.values()))
rows=[]
solkeys={}
for c,P in D.items():
 d=[sum(i in q for q in P) for i in V]
 # enumerate private fillers p_i and sizes s_i=d_i+p_i in 3..5
 opts=[]
 for x in d:opts.append(range(max(0,3-x),5-x+1))
 def rec(i,pp):
  if i==6:
   ss=[d[j]+pp[j] for j in V];C=sum(cost(x) for x in ss)
   if C>23:return
   sup=len(P)+sum(pp)
   if sup>13:return
   key=canon_dp(P,tuple(pp))
   if key not in solkeys:
    solkeys[key]=(P,tuple(pp),ss,C,sup)
   return
  for x in opts[i]:rec(i+1,pp+[x])
 rec(0,[])
print('solutions design+private unlabeled',len(solkeys))
print('size composition dist')
CC=Counter(tuple(sorted(v[2])) for v in solkeys.values())
for k,v in sorted(CC.items()):print(k,v)
# compare reconstructed core configurations by extracting design/private
recon=[]
def parse_config(ms):
 # intersection design points: group pairs by actual point
 incid=[[] for _ in range(6)]
 pointgroups={}
 for x in range(13):
  q=frozenset(i for i,m in enumerate(ms) if m>>x&1)
  if len(q)>=2:pointgroups[x]=q
  elif len(q)==1:incid[next(iter(q))].append(x)
 P=frozenset(pointgroups.values())
 # private count per block is size - incidence count in design
 p=[]
 for i in range(6):
  di=sum(i in q for q in P)
  p.append(ms[i].bit_count()-di)
 return P,tuple(p)
for line in open('/tmp/proofcert/reconstructed_clique6_cores.txt'):
 pp=line.split();ms=list(map(int,pp[2:]));P,p=parse_config(ms);key=canon_dp(P,p)
 recon.append((pp[0],key,P,p,ms))
 print(pp[0],'key in sols',key in solkeys,'sizes',[x.bit_count() for x in ms],'Pblocks',sorted(map(len,P)),'p',p)
print('recon unique keys',len(set(x[1] for x in recon)),'solution keys hit',len(set(x[1] for x in recon)&set(solkeys)))
print('missing recon?',len(set(solkeys)-set(x[1] for x in recon)))
# write detailed solution table
with open('/tmp/clique6_pbd_solutions.txt','w') as f:
 for i,(key,v) in enumerate(sorted(solkeys.items())):
  P,p,ss,C,sup=v
  f.write(f'{i} sizes{ss} cost{C} support{sup} private{p} design{sorted((sorted(q) for q in P))}\n')
