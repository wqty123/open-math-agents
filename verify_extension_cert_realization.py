import json,itertools,sys
bad=[];total=0;exsum=0
for ln,line in enumerate(open('/tmp/extension_cert_realization.jsonl'),1):
 total+=1;w=json.loads(line);n=w['n'];caps=w['caps'];blocks=[0]*n;pt=0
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
 expect=[];sups=[]
 for tri in itertools.combinations(range(13),3):
  m=sum(1<<x for x in tri)
  if any((m&b).bit_count()>1 for b in blocks):continue
  if hask6(blocks+[m]):continue
  u=(union|m).bit_count()
  if 12<=u<=13:expect.append(m);sups.append(u)
 if expect!=w['extensions'] or sups!=w['extension_supports']:bad.append((ln,'mismatch'))
 if len(set(expect))!=len(expect):bad.append((ln,'duplicate'))
 exsum+=len(expect)
print('cores',total,'extensions',exsum,'bad',len(bad))
if bad:print(bad[:10]);sys.exit(1)
