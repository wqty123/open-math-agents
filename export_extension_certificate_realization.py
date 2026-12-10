import json,itertools
out=[]
for line in open('/tmp/realization_witnesses.jsonl'):
 w=json.loads(line)
 if not((w['n']==9 and w['mode']=='one4') or (w['n']==10 and w['mode']=='all3')):continue
 cost=sum(x*(x-1)//2-1 for x in w['caps'])
 if cost>21:continue
 n=w['n'];caps=w['caps'];blocks=[0]*n;pt=0
 for cm in w['cliques']:
  for i in range(n):
   if cm>>i&1:blocks[i]|=1<<pt
  pt+=1
 for i in range(n):
  while blocks[i].bit_count()<caps[i]:blocks[i]|=1<<pt;pt+=1
 union=0
 for b in blocks:union|=b
 def hask6(ms):
  nn=len(ms)
  for z in itertools.combinations(range(nn),6):
   if all((ms[i]&ms[j]) for i,j in itertools.combinations(z,2)):return True
  return False
 vals=[]
 for tri in itertools.combinations(range(13),3):
  m=sum(1<<x for x in tri)
  if any((m&b).bit_count()>1 for b in blocks):continue
  if hask6(blocks+[m]):continue
  u=(union|m).bit_count()
  if 12<=u<=13:vals.append((m,u))
 x=dict(w,corecost=cost,coresupport=union.bit_count(),extensions=[m for m,u in vals],extension_supports=[u for m,u in vals])
 out.append(x)
for x in out:print(json.dumps(x,separators=(',',':')))
