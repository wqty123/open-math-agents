# Build and fully audit terminal certificates for the three known pure-AP exceptional rows.
import json
rows=[
 [7,25,98,392,1568,2177,2320,577,5121,4132,2088],
 [7,25,98,392,1568,2177,2320,577,5121,4132,4610],
 [7,25,98,140,800,1344,2177,5152,2568,4240,2068],
]
tris=[[[v for v in range(13) if m>>v&1] for m in ms] for ms in rows]
# strict canonical witnesses for first two, decoded above
certs=[
 {
  'name':'counterexample1_prefix_nonabelian','masks':rows[0],
  'labels':[10,4,3,9,8,6,2,12,11,7,5,1,0],
  'anchors':[
   ['loop',1,2,0,None],['loop',0,4,3,None],['loop',5,6,1,None],['cross',7,8,3,11],
   ['loop',9,10,5,None],['loop',0,11,7,None],['loop',4,11,8,None],['loop',0,9,6,None],
   ['loop',0,12,10,None],['loop',5,12,2,None],['loop',3,5,11,None]],
  'colors':[7,5,8,10,12,11,9,4,10,6,2]
 },
 {
  'name':'counterexample2_prefix_abelian','masks':rows[1],
  'labels':[6,10,2,7,8,4,12,9,11,5,3,1,0],
  'anchors':[
   ['loop',1,2,0,None],['loop',0,4,3,None],['cross',5,6,1,0],['loop',3,8,7,None],
   ['loop',9,10,5,None],['loop',0,7,11,None],['loop',4,11,8,None],['loop',0,9,6,None],
   ['loop',0,12,10,None],['loop',5,12,2,None],['loop',1,12,9,None]],
  'colors':[12,1,3,5,8,2,9,11,6,4,10]
 },
 {
  'name':'counterexample3_cpsat_mincross','masks':rows[2],
  'labels':[8,0,4,2,9,7,1,10,6,5,11,12,3],
  'anchors':[
   ['loop',0,1,2,None],['loop',0,4,3,None],['loop',1,6,5,None],['cross',3,7,2,0],
   ['loop',5,9,8,None],['loop',6,10,8,None],['loop',0,11,7,None],['loop',10,12,5,None],
   ['loop',9,11,3,None],['loop',4,7,12,None],['loop',4,11,2,None]],
  'colors':[4,12,8,1,7,12,7,1,4,0,8]
 }
]

def audit(cert,tri):
 x=cert['labels'];errors=[]
 if sorted(x)!=list(range(13)):errors.append('labels_not_permutation')
 cov=[set() for _ in range(13)]
 for T in tri:
  for a in T:
   for b in T:
    if a!=b:cov[a].add(b)
 inv={a:v for v,a in enumerate(x)}
 # anchors and canonical safety
 for bi,(anch,T) in enumerate(zip(cert['anchors'],tri)):
  typ,X,Y,Z,W=anch
  if sorted((X,Y,Z))!=sorted(T):errors.append(f'anchor_vertices_{bi}')
  if typ=='loop':val=(x[X]+x[Y]-2*x[Z])%13
  else:
   val=(x[X]+x[Y]-x[Z]-x[W])%13
   if W not in cov[Z]:errors.append(f'cross_not_shielded_{bi}')
  if val:errors.append(f'anchor_equation_{bi}')
 # generalized safety of assigned colors
 for bi,(T,c) in enumerate(zip(tri,cert['colors'])):
  for v in T:
   pv=inv[(c-x[v])%13]
   if pv!=v and pv not in cov[v]:errors.append(f'unsafe_{bi}_{v}')
 # large-large proper
 for i in range(11):
  for j in range(i+1,11):
   if set(tri[i])&set(tri[j]) and cert['colors'][i]==cert['colors'][j]:errors.append(f'large_conflict_{i}_{j}')
 # residual pair terminal audit
 pairs=[]
 for a in range(13):
  for b in range(a+1,13):
   if b not in cov[a]:pairs.append((a,b,(x[a]+x[b])%13))
 # pair-pair proper on intersecting pairs automatic but audit
 for i,(a,b,c) in enumerate(pairs):
  for d,e,cc in pairs[i+1:]:
   if len({a,b}&{d,e}) and c==cc:errors.append('pair_pair_conflict')
 # large-pair proper
 for bi,T in enumerate(tri):
  for a,b,c in pairs:
   if (a in T or b in T) and cert['colors'][bi]==c:errors.append(f'large_pair_conflict_{bi}_{a}_{b}')
 return errors,pairs
out=[]
for cert,tri in zip(certs,tris):
 errors,pairs=audit(cert,tri)
 cert2=dict(cert);cert2['residual_pair_count']=len(pairs);cert2['audit_errors']=errors
 out.append(cert2)
 print(cert['name'],'errors',len(errors),errors[:5],'pairs',len(pairs))
open('/tmp/ap_exception_terminal_certificates.json','w').write(json.dumps(out,indent=2))
