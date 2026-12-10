import json
rows=[json.loads(x) for x in open('/tmp/extension_cert_realization.jsonl')]
canon=[]
for line in open('/tmp/lowcore_canonperm.txt'):
 a,b=line.split('|');canon.append((list(map(int,a.split())),list(map(int,b.split()))))
out=[]
for w,(key,perm) in zip(rows,canon):
 if list(map(int,w['key'].split()))!=key:raise SystemExit('key mismatch')
 def move(mask):
  z=0
  for x in range(13):
   if mask>>x&1:z|=1<<perm[x]
  return z
 ww=dict(w)
 ww['witness_extensions']=w['extensions']
 ww['extensions']=[move(x) for x in w['extensions']]
 ww['extension_supports']=[(sum(1 for v in key)+0) for _ in []] # placeholder removed below
 # recompute union support exactly in canonical coordinates
 coreunion=0
 for b in key:coreunion|=b
 ww['extension_supports']=[(coreunion|x).bit_count() for x in ww['extensions']]
 ww['coreblocks']=key
 ww['semantics']='extensions are aligned to canonical coreblocks/key coordinates; witness_extensions are original witness-label coordinates'
 out.append(ww)
for w in out:print(json.dumps(w,separators=(',',':')))
