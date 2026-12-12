import json
bad=[];tot=0
for line in open('/tmp/dvfec_terminal_edge_hard_certs.jsonl'):
 r=json.loads(line);tot+=1
 ms=r['lines'];bc=r['bc'];K=len(ms);err=None
 if len(bc)!=K:err='bclen'
 for i in range(K):
  if bin(ms[i]).count('1')<3:err='size'
  if not 0<=bc[i]<7:err='bcrange'
  for j in range(i+1,K):
   if bin(ms[i]&ms[j]).count('1')>1:err='nonlinear'
   if (ms[i]&ms[j]) and bc[i]==bc[j]:err='bigcolor'
 covered=set()
 for m in ms:
  vs=[v for v in range(13) if m>>v&1]
  for ai,a in enumerate(vs):
   for b in vs[ai+1:]:covered.add((a,b))
 edges=[(i,j) for i in range(13) for j in range(i+1,13) if (i,j) not in covered]
 ec=r['ec']
 if len(ec)!=len(edges):err='len'
 at=[0]*13
 for x,(u,v) in zip(ec,edges):
  if not 0<=x<13:err='range'
  if at[u]>>x&1 or at[v]>>x&1:err='vertexrepeat'
  at[u]|=1<<x;at[v]|=1<<x
  for i,m in enumerate(ms):
   if ((m>>u&1) or (m>>v&1)) and bc[i]==x:err='cross'
 if err:bad.append((r['si'],err))
print('tot',tot,'bad',len(bad),bad[:5])
