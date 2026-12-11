exec(open('/tmp/audit_canonical_transport_alliso.py').read().split('\norigf=')[0])
import gzip,json,random
random.seed(1)
sel=set(random.sample(range(915889),200))
orig={}
with gzip.open('/home/ubuntu/attachments/dc5c042f-7f7c-45f9-9b7e-4bfba966862f/exactfive_full_d11_s13_keyed.jsonl.gz','rt') as f:
 for idx,line in enumerate(f):
  if idx in sel:orig[idx]=json.loads(line)
  if len(orig)==len(sel):break
cans={}
with gzip.open('/home/ubuntu/attachments/ff32e910-9e56-41e6-a3d2-6450dab04577/exactfive_full_d11_s13_canonical.jsonl.gz','rt') as f:
 for line in f:
  r=json.loads(line)
  if r.get('srci') in sel:cans[r['srci']]=r
  if len(cans)==len(sel):break
res={};bad=[]
for idx in sorted(sel):
 if idx not in orig or idx not in cans:
  res['missing']=res.get('missing',0)+1;continue
 ok,why=auditpair(orig[idx],cans[idx]);key=why if not ok else 'ok'
 res[key]=res.get(key,0)+1
 if not ok:bad.append((idx,why))
print('random canonical transport audit',len(sel),res,'bad',bad[:5])
