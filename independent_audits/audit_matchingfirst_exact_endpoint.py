# Independent exact-endpoint audit of matching-first witnesses:
# proper full K13 edge-coloring + proper large colors + exact Lean compatibility.
import json,sys,collections
E=[(u,v) for u in range(13) for v in range(u+1,13)]
def audit(path):
 bad=[];n=0;reshist=collections.Counter()
 for li,line in enumerate(open(path)):
  x=json.loads(line);n+=1;bs=x['blocks'];lc=x['largecolors'];ec=x['edgecolors']
  def fail(msg):bad.append((li,x.get('row_index'),msg))
  if len(ec)!=78 or len(lc)!=len(bs):fail('length');continue
  # largeblock proper color
  masks=[]
  for i,a in enumerate(bs):
   for j in range(i):
    if a&bs[j] and lc[i]==lc[j]:fail('large color collision')
  # edge properness
  for v in range(13):
   inc=[ec[z] for z,(a,b) in enumerate(E) if a==v or b==v]
   if len(inc)!=12 or len(set(inc))!=12 or any(not 0<=c<13 for c in inc):fail('edge properness')
  # exact compatibility: color of an edge touching a same-colored large block implies co-cover
  for z,(u,v) in enumerate(E):
   c=ec[z]
   for i,m in enumerate(bs):
    if lc[i]==c and (m>>u)&1:
     if not ((m>>v)&1 or any(u!=v and (mm>>u)&1 and (mm>>v)&1 for mm in bs)):
      fail('compatibility')
      break
     # Lean requires some D containing both, not necessarily same block
     if not any((mm>>u)&1 and (mm>>v)&1 for mm in bs):fail('compatibility uncovered')
  # stronger exact check directly
  for z,(u,v) in enumerate(E):
   c=ec[z]
   for i,m in enumerate(bs):
    if lc[i]==c and ((m>>u)&1) and not any((mm>>u)&1 and (mm>>v)&1 for mm in bs):fail('exact compat fail')
  if 'residual' in x:reshist[(x['residual'],)]+=1
 print(path,'n',n,'bad',len(bad),bad[:5])
for p in sys.argv[1:]:audit(p)
