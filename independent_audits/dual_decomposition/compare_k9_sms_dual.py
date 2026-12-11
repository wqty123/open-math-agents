import sys,collections,subprocess
sys.path.insert(0,'/tmp')
from enum_dual_reverse import gen_graphs,branch_completions,encode_combined,canon,g6

def compress_primal(masks,K):
 # returns K, simple graph adjacency among big-triple indices and branch masks
 inc=[[] for _ in range(K)]
 support=[]
 for v in range(13):
  xs=[i for i,m in enumerate(masks) if m>>v&1]
  if xs:support.append(xs)
 for v,xs in enumerate(support):
  if len(xs)<2:raise ValueError(('leaf',v,xs))
  for i in xs:inc[i].append(v)
 adj=[0]*K;branches=[]
 for xs in support:
  if len(xs)==2:
   i,j=xs
   if adj[i]>>j&1:raise ValueError('parallel')
   adj[i]|=1<<j;adj[j]|=1<<i
  else:branches.append(sum(1<<x for x in xs))
 return adj,branches

def canonical_rows(fn,K):
 keys=[];bad=[]
 for ln,line in enumerate(open(fn)):
  try:
   ms=[int(x,16) for x in line.split(' : ')[0].split()]
   adj,branches=compress_primal(ms,K)
   keys.append((ln,encode_combined(K,adj,branches),len(branches)))
  except Exception as e:bad.append((ln,str(e)))
 # need canonicalize by same B per type; group
 out=set();counts=collections.Counter()
 for B,grp in collections.defaultdict(list,{}).items():pass
 groups=collections.defaultdict(list)
 for ln,g,B in keys:groups[B].append((ln,g))
 for B,grp in groups.items():
  cc=canon([g for _,g in grp],K,B)
  # canon Counter keys are canonical g6
  for c in cc:out.add(c)
  counts[B]=len(cc)
 return out,counts,bad

def generated_keys(K,sizetypes):
 out=set();counts={}
 for sizes in sizetypes:
  lines=[]
  for adj in gen_graphs(K):
   for brs in branch_completions(K,adj[:],sizes):lines.append(encode_combined(K,adj,brs))
  cc=canon(lines,K,len(sizes));out.update(cc);counts[tuple(sizes)]=len(cc)
 return out,counts

wkeys,wcnt,bad=canonical_rows('/tmp/leafsample/K9t_leafless/bigline_config_witness.txt',9)
gkeys,gcnt=generated_keys(9,[[3],[5],[4,3],[3,3,3]])
print('witness bad',len(bad),'witness classes',len(wkeys),wcnt)
print('generated classes',len(gkeys),gcnt)
print('witness subset generated?',wkeys<=gkeys,'intersection',len(wkeys&gkeys),'missing from sms',len(gkeys-wkeys),'extra sms',len(wkeys-gkeys))
