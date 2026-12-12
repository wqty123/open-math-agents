import re,time
path='/home/ubuntu/attachments/eb785835-816d-4c2d-9b2e-8379cc28300f/CanonicalScale1000ChunkMatrix.lean'
s=open(path).read()
rows=[]
for m in re.finditer(r'\(\[([0-9,]+)\],(\d+)\)',s):
 rows.append(([int(x) for x in m.group(1).split(',')],int(m.group(2))))
print('parsed',len(rows))
pairs=[(i,j) for i in range(13) for j in range(i+1,13)]
def solve(row):
 large,packed=row
 large=large[:]  # assume canonical sorted large input order
 covered=[False]*78
 for bi,(a,b) in enumerate(pairs):
  pm=(1<<a)|(1<<b)
  for x in large:
   if pm & ~x ==0:covered[bi]=True;break
 active=[(i,j,k) for k,(i,j) in enumerate(pairs) if not covered[k]]
 # completeBlocks index: len(large)+ active ordinal. pairIndices order equals implicitPairBlocks order.
 cons=[]
 for ordidx,(i,j,k) in enumerate(active):
  idx=len(large)+ordidx
  c=(packed>>(4*idx))&15
  if c>=13:return None,'badcolor',len(active)
  cons.append((i,j,c))
 assign={};used=set()
 def okvar(x,val):
  for i,j,c in cons:
   if i==x and j in assign and (val+assign[j])%13!=c:return False
   if j==x and i in assign and (assign[i]+val)%13!=c:return False
  return True
 def backtrack():
  if len(assign)==13:return True
  best=None;bestds=None
  for x in range(13):
   if x in assign:continue
   ds=[]
   for v in range(13):
    if v not in used and okvar(x,v):ds.append(v)
   if not ds:return False
   if best is None or len(ds)<len(bestds):best,bestds=x,ds
   if len(ds)==1:break
  for v in bestds:
   assign[best]=v;used.add(v)
   if backtrack():return True
   used.remove(v);del assign[best]
  return False
 if backtrack():
  return [assign[i] for i in range(13)],None,len(active)
 return None,'nosol',len(active)
st=time.time();ok=0;fail=[];act=[]
for idx,r in enumerate(rows):
 w,err,nact=solve(r);act.append(nact)
 if w:ok+=1
 else:fail.append((idx,err))
print('cyclic color witness',ok,'/',len(rows),'fail',len(fail),fail[:10],'time',time.time()-st)
print('active min/avg/max',min(act),sum(act)/len(act),max(act))
