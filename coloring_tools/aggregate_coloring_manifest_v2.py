import json,glob,os,hashlib,collections
OUT='/home/ubuntu/coloring_prod_minparent_cap12288'
BASE='/home/ubuntu/coloring_shards_minparent_modpoly3_cap12288_20261213'
man=[json.loads(x) for x in open(BASE+'/shards.jsonl')]
rows=[];missing=[];fail=[];badhash=[]
for x in man:
 sid=x['shard'];f=f'{OUT}/checks/shard{sid:05d}.json';lp=f'{OUT}/leaves/shard{sid:05d}.lean'
 if not os.path.exists(f):missing.append(sid);continue
 try:r=json.load(open(f))
 except Exception:fail.append({'shard':sid,'error':'bad json'});continue
 if r.get('local_check',{}).get('verdict')!='rc0':
  fail.append({'shard':sid,'error':r.get('local_check',{}).get('verdict'),'stderr':r.get('local_check',{}).get('stderr','')[-300:]})
  continue
 if os.path.exists(lp):
  h=hashlib.sha256(open(lp,'rb').read()).hexdigest();r['bytes']=os.path.getsize(lp);r['lean_sha256']=h
  old=r.get('sha256')
  if old and old!=h:badhash.append(sid)
  r['sha256']=h
  r['rows']=x['row_count'];r['support']=x['support'];r['lo']=x['lo'];r['hi']=x['hi'];r['key_count']=x['key_count'];r['hard_row_count']=x['hard_row_count'];r['maxK']=x['maxK']
 rows.append(r)
rows.sort(key=lambda r:r.get('shard',int(os.path.basename(r['path']).split('.')[0].replace('shard',''))))
reg=OUT+'/manifest_registry.jsonl'
with open(reg,'w') as o:
 for r in rows:o.write(json.dumps(r,separators=(',',':'))+'\n')
kinds=collections.Counter(r.get('kind') for r in rows)
compiles=[r.get('compile_secs') or r.get('local_check',{}).get('lean_secs') or r.get('local_check',{}).get('secs') or 0 for r in rows]
summary={'schema':'erdos19-coloring-production-minparent-modpoly3-cap12288-manifest-v2','expected_shards':len(man),'registered':len(rows),'missing':len(missing),'failures':len(fail),'coverage_rows':sum(r.get('rows',0) for r in rows),'expected_rows':sum(x['row_count'] for x in man),'bytes':sum(r.get('bytes',0) for r in rows),'max_bytes':max((r.get('bytes',0) for r in rows),default=0),'min_lint_margin_bytes':min((512*1024-r.get('bytes',0) for r in rows),default=0),'max_compile_secs':max(compiles,default=0),'compile_secs_sum':sum(compiles),'kinds':dict(kinds),'over_512KiB':sum(r.get('bytes',0)>=512*1024 for r in rows),'hash_mismatches':badhash,'missing_shards':missing,'failure_shards':[x['shard'] for x in fail],'input_hashes':{'target_rows_sha256':'81f8cf938434b6634ce161a232113b8c78834463eed4d213c01170f175bacc24','ranked_certificates_sha256':'d32ad2013ab01be65db0a86bc1b788418f8a06960aa8af348b9c07e5057dbc96','ranked_perms_sha256':'dd977646b3f06f389ca8bc8ff501cb1a64af32467d61e3f845d9310675cf9733','assignments_sha256':'b9f9bc6fafe35f95f047a2275c59bd667edf00e6404e2f257c297d4801638bb1'}}
open(OUT+'/manifest_summary.json','w').write(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
