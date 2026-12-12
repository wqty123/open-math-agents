#!/usr/bin/env python3
import json,struct,os,subprocess,sys,concurrent.futures,time
BASE='/home/ubuntu/coloring_shards_minparent_modpoly3_cap16384_20261213'
TMP='/tmp/cap16_rankmux_est'
os.makedirs(TMP+'/ordinals',exist_ok=True)
man=[json.loads(x) for x in open(BASE+'/shards.jsonl')]
blob=open(BASE+'/ordinals_u32.bin','rb').read()

def one(x):
 sid=x['shard'];ordfile=f"{TMP}/ordinals/shard{sid:05d}.txt"
 if not os.path.exists(ordfile):
  arr=struct.unpack_from('<'+str(x['row_count'])+'I',blob,4*x['ordinal_offset'])
  open(ordfile,'w').write(','.join(map(str,arr)))
 stem=f'{TMP}/s{sid:05d}';lean=stem+'.lean'
 try:
  subprocess.run(['python3','/home/ubuntu/cycgen/gen_coloring_leaf_rankmux.py',lean,'--ordinals',ordfile,'--allow-oversize'],check=True,capture_output=True)
  subprocess.run(['python3','/home/ubuntu/cycgen/strip_lean_comments.py',lean,stem+'.stripped'],check=True,capture_output=True)
  subprocess.run(['python3','/home/ubuntu/cycgen/pack_runs_in_lean.py',stem+'.stripped',stem+'.packed'],check=True,capture_output=True)
  subprocess.run(['python3','/home/ubuntu/cycgen/dce_lean_decls.py',stem+'.packed',stem+'.dce','shardCatalog_properColoring','properColoring_conjunct_of_subset'],check=True,capture_output=True)
  r={'shard':sid,'rows':x['row_count'],'key_count':x['key_count'],'raw':os.path.getsize(lean),'stripped':os.path.getsize(stem+'.stripped'),'packed':os.path.getsize(stem+'.packed'),'dce':os.path.getsize(stem+'.dce')}
 except Exception as e:r={'shard':sid,'error':str(e)}
 for ext in ['.lean','.stripped','.packed','.dce']:
  try:os.remove(stem+ext)
  except OSError:pass
 return r
st=time.time();out=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=int(sys.argv[1]) if len(sys.argv)>1 else 6) as ex:
 for r in ex.map(one,man):
  out.append(r)
  if len(out)%25==0:print('done',len(out),flush=True)
open('/tmp/cap16_rankmux_est/results.json','w').write(json.dumps(out,indent=2))
ok=[x for x in out if 'error' not in x]
for fld in ['raw','stripped','packed','dce']:
 xs=sorted((x[fld],x['shard'],x['key_count']) for x in ok)
 print(fld,'max',xs[-5:],'overcap',sum(v>=512*1024 for v,_,_ in xs),'mean',sum(v for v,_,_ in xs)/len(xs))
print('errors',sum('error'in x for x in out),'secs',time.time()-st)
