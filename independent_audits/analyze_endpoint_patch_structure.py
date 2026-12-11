# Structure of minimum endpoint-template patches for first30 sample rows.
import json,collections
exec(open('/tmp/test_endpoint_patch_library2.py').read().split('FIXED=')[0])
# recover minpatch and helpers already in prefix
def baseass(bs,perm):
 lines=complete_lines(bs);base=[]
 for A in lines:
  ps=sorted(perm[v]+1 for v in A);base.append((ps[0]+ps[-1]-1)%13)
 return lines,base
def conflicts(lines,base):
 out=set()
 for i,A in enumerate(lines):
  for j in range(i):
   if set(A).intersection(lines[j]) and base[i]==base[j]:out.add(i);out.add(j)
 return out
rows=[]
for line in open('/tmp/splitpkg/split_independent_witnesses.jsonl'):
 z=json.loads(line);rows.append(z)
ov=[];stats=collections.Counter();examples=[]
for z in rows[:30]:
 d,st,a,base=minpatch(z['blocks'],tuple(z['perm']),tl=3)
 lines,bb=baseass(z['blocks'],tuple(z['perm']))
 assert base==bb
 patch={i for i,(x,y) in enumerate(zip(a,base)) if x!=y}
 conf=conflicts(lines,base)
 ov.append((len(patch),len(conf),len(patch&conf),len(patch-conf),len(conf-patch)))
 for i in patch:stats[('patch',len(lines[i]))]+=1
 for i in conf:stats[('conf',len(lines[i]))]+=1
 if len(examples)<3:examples.append((z['row_index'],sorted(patch),sorted(conf),[(i,lines[i],base[i],a[i]) for i in sorted(patch)[:12]]))
print('patch,conf,intersection,patchonly,confonly')
print(collections.Counter(ov));print('means',[sum(x[i] for x in ov)/len(ov) for i in range(5)])
print('stats',stats)
print('examples',examples[:1])
