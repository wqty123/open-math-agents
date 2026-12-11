import subprocess,itertools,collections,time,sys

def parse_g6(s):
 s=s.strip();n=ord(s[0])-63;bits=[]
 for ch in s[1:]:
  x=ord(ch)-63
  for k in range(5,-1,-1):bits.append((x>>k)&1)
 adj=[0]*n;p=0
 for j in range(1,n):
  for i in range(j):
   if p<len(bits) and bits[p]:adj[i]|=1<<j;adj[j]|=1<<i
   p+=1
 return n,adj

def g6(n,adj):
 bits=[]
 for j in range(1,n):
  for i in range(j):bits.append(1 if adj[i]>>j&1 else 0)
 while len(bits)%6:bits.append(0)
 out=[chr(n+63)]
 for z in range(0,len(bits),6):
  x=0
  for b in bits[z:z+6]:x=(x<<1)|b
  out.append(chr(x+63))
 return ''.join(out)

def encode_combined(K,adj,branches):
 B=len(branches);n=K+B;aa=adj[:]+[0]*B
 for bi,b in enumerate(branches):
  node=K+bi
  for v in range(K):
   if b>>v&1:aa[v]|=1<<node;aa[node]|=1<<v
 return g6(n,aa)

def canon(lines,K,B):
 if not lines:return collections.Counter()
 part='a'*K+'b'*B
 p=subprocess.run(['/tmp/nauty27r4/labelg','-q','-g','-f'+part],input='\n'.join(lines)+'\n',text=True,capture_output=True)
 if p.returncode:raise RuntimeError(p.stderr)
 return collections.Counter(p.stdout.strip().splitlines())

def gen_graphs(K):
 p=subprocess.run(['/tmp/nauty27r4/geng',str(K),'-D3','-q'],capture_output=True,text=True)
 if p.returncode:raise RuntimeError(p.stderr)
 return [parse_g6(x)[1] for x in p.stdout.splitlines() if x.strip()]

def branch_completions(K,adj,sizes):
 deg=[x.bit_count() for x in adj];need=[3-x for x in deg]
 if sum(need)!=sum(sizes):return []
 edge_mask=[0]*K
 for v in range(K):edge_mask[v]=adj[v]
 cands=[]
 posinfo=[]
 for pos,s in enumerate(sizes):
  arr=[]
  for comb in itertools.combinations(range(K),s):
   m=sum(1<<x for x in comb)
   # cannot choose a vertex more often than deficit; pair inside existing edge forbidden
   if any(need[v]<=0 for v in comb):continue
   bad=False
   for i,a in enumerate(comb):
    for b in comb[i+1:]:
     if edge_mask[a]>>b&1:bad=True;break
    if bad:break
   if not bad:arr.append(m)
  posinfo.append(arr)
 # recursive exact incidence coverage, equal-size positions sorted by mask to avoid permutation duplicates
 out=[]
 def rec(pos,brs):
  if pos==len(sizes):
   if all(x==0 for x in need):out.append(tuple(brs))
   return
  s=sizes[pos]
  for m in posinfo[pos]:
   # deficit availability
   vs=[v for v in range(K) if m>>v&1]
   if any(need[v]<=0 for v in vs):continue
   # pairwise branch intersection <=1
   if any((m&u).bit_count()>1 for u in brs):continue
   if pos and sizes[pos-1]==s and m<=brs[-1]:continue
   for v in vs:need[v]-=1
   # pruning total remaining capacity
   brs.append(m);rec(pos+1,brs);brs.pop()
   for v in vs:need[v]+=1
 rec(0,[])
 return out

def enum_type(K,sizes):
 t=time.time();graphs=gen_graphs(K);used=0;lines=[];byg=[]
 for adj in graphs:
  comps=branch_completions(K,adj[:],sizes)
  if comps:
   used+=1;byg.append(len(comps))
   for brs in comps:lines.append(encode_combined(K,adj,brs))
 cc=canon(lines,K,len(sizes))
 return {'graphs':len(graphs),'graphs_with_completion':used,'raw_completions':len(lines),'classes':len(cc),'multdist':collections.Counter(cc.values()),'time':time.time()-t,'pergraph':collections.Counter(byg)}

if __name__=='__main__':
 for K,sizes in [(8,[]),(9,[3]),(9,[5]),(9,[4,3]),(9,[3,3,3])]:
  r=enum_type(K,sizes)
  print(K,sizes,{x:r[x] for x in ['graphs','graphs_with_completion','raw_completions','classes']},'time',round(r['time'],2),'multdist',r['multdist'],'pergraph',r['pergraph'])
