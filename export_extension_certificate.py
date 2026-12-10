import json,itertools
out=[]
for fn in ['/tmp/geowit/d9join_one4.jsonl','/tmp/geowit/d10join_all3.jsonl']:
 for line in open(fn):
  w=json.loads(line);n=w['n'];caps=w['caps'];blocks=[0]*n;pt=0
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
    ok=True
    for i,j in itertools.combinations(z,2):
     if not(ms[i]&ms[j]):ok=False;break
    if ok:return True
   return False
  vals=[]
  for tri in itertools.combinations(range(13),3):
   m=sum(1<<x for x in tri)
   if any((m&b).bit_count()>1 for b in blocks):continue
   if hask6(blocks+[m]):continue
   u=(union|m).bit_count()
   if 12<=u<=13:vals.append((m,u))
  cost=sum(x.bit_count()*(x.bit_count()-1)//2-1 for x in blocks)
  out.append(dict(w,corecost=cost,coresupport=union.bit_count(),extensions=[m for m,u in vals],extension_supports=[u for m,u in vals]))
for x in out:print(json.dumps(x,separators=(',',':')))
