import os,json,struct,subprocess,time,hashlib,re,sys
from concurrent.futures import ThreadPoolExecutor,as_completed
BASE='/home/ubuntu/coloring_shards_minparent_modpoly3_cap12288_20261213'
OUT='/home/ubuntu/coloring_prod_minparent_cap12288'
GEN='/home/ubuntu/cycgen/gen_coloring_leaf_compressed.py'
CWD='/home/ubuntu/workproof/mathlib_bridge_3e033b01/mathlib_bridge'
def sha_file(path):
 h=hashlib.sha256()
 with open(path,'rb') as f:
  for b in iter(lambda:f.read(1<<20),b''):h.update(b)
 return h.hexdigest()
def load():
 man=[json.loads(x) for x in open(BASE+'/shards.jsonl')]
 blob=open(BASE+'/ordinals_u32.bin','rb').read()
 return man,blob
def one(x,blob,force=False):
 sid=x['shard'];os.makedirs(OUT+'/ordinals',exist_ok=True);os.makedirs(OUT+'/leaves',exist_ok=True);os.makedirs(OUT+'/checks',exist_ok=True);os.makedirs(OUT+'/tmp',exist_ok=True)
 leaf=f'{OUT}/leaves/shard{sid:05d}.lean';ck=f'{OUT}/checks/shard{sid:05d}.json'
 if os.path.exists(ck) and not force:
  try:
   old=json.load(open(ck))
   if old.get('local_check',{}).get('verdict')=='rc0' and old.get('sha256')==sha_file(leaf):return old
  except Exception:pass
 arr=struct.unpack_from('<'+str(x['row_count'])+'I',blob,4*x['ordinal_offset'])
 ordfile=f'{OUT}/ordinals/shard{sid:05d}.txt'
 if not os.path.exists(ordfile):open(ordfile,'w').write(','.join(map(str,arr)))
 t0=time.time()
 g=subprocess.run(['python3',GEN,leaf,'--ordinals',ordfile],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
 if g.returncode:
  res={'path':leaf,'shard':sid,'local_check':{'verdict':'generator_failed','stderr':g.stderr[-1000:]}}
  open(ck,'w').write(json.dumps(res)+'\n');return res
 # prepend exact production bucket metadata after the existing generated header, compactly.
 s=open(leaf).read()
 meta=f"-- prod.shard: {sid}\n-- prod.kind: coloring_keycomplete_minparent_modpoly3\n-- prod.support: {x['support']}\n-- prod.bucket.lo: {x['lo']}\n-- prod.bucket.hi: {x['hi']}\n-- prod.rows: {x['row_count']}\n-- prod.key_count: {x['key_count']}\n-- prod.hard_rows: {x['hard_row_count']}\n"
 pos=s.index('import Mathlib')
 s=s[:pos]+meta+s[pos:]
 open(leaf,'w').write(s)
 if len(s.encode())>=512*1024:
  res={'path':leaf,'shard':sid,'local_check':{'verdict':'lint_cap_exceeded','stderr':f'final raw leaf exceeds 512KiB lint cap: {len(s.encode())} bytes'}}
  open(ck,'w').write(json.dumps(res)+'\n');return res
 # Compile exact file plus an axiom-audit trailing print in a temporary copy.
 tmp=f'{OUT}/tmp/shard{sid:05d}.axioms.lean'
 open(tmp,'w').write(s+'\n#print axioms shardCatalog_properColoring\n')
 p=subprocess.run(['/usr/bin/time','-f','TIMESEC=%e RSSKB=%M','lake','env','lean',tmp],cwd=CWD,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
 dt=time.time()-t0
 ax=''
 for line in p.stdout.splitlines():
  if 'depends on axioms:' in line:ax=line.strip()
 mt=re.search(r'TIMESEC=([0-9.]+) RSSKB=(\d+)',p.stderr)
 res={'path':leaf,'parent':None,'kind':'coloring_keycomplete_minparent_modpoly3','bucket':{'lo':x['lo'],'hi':x['hi'],'key':'modpoly-r3-w64','support':x['support']},'lanes':x['row_count'],'bytes':os.path.getsize(leaf),'sha256':sha_file(leaf),'data_hash':hashlib.sha256(open(ordfile,'rb').read()).hexdigest(),'ordinal_offset':x['ordinal_offset'],'ordinals_crc32':x['ordinals_crc32'],'hard_row_count':x['hard_row_count'],'key_spec':x['key_spec'],'local_check':{'verdict':'rc0' if p.returncode==0 else f'rc{p.returncode}','secs':round(dt,3),'lean_secs':float(mt.group(1)) if mt else None,'peak_rss_kb':int(mt.group(2)) if mt else None,'axioms':ax,'stderr_tail':p.stderr[-1000:]}}
 open(ck,'w').write(json.dumps(res,separators=(',',':'))+'\n')
 try:os.remove(tmp)
 except OSError:pass
 return res
def main():
 workers=int(sys.argv[1]) if len(sys.argv)>1 else 3
 man,blob=load();os.makedirs(OUT,exist_ok=True)
 print('starting',len(man),'workers',workers,flush=True)
 done=[];fail=[]
 with ThreadPoolExecutor(max_workers=workers) as ex:
  futs=[ex.submit(one,x,blob) for x in man]
  for i,f in enumerate(as_completed(futs),1):
   r=f.result();done.append(r)
   if r['local_check']['verdict']!='rc0':fail.append(r)
   print(f"{i}/{len(man)} shard{r.get('shard')} {r['local_check']['verdict']} bytes={r.get('bytes')} secs={r['local_check'].get('secs')}",flush=True)
 agg={'schema':'erdos19-coloring-production-minparent-modpoly3-cap12288-batch-v1','count':len(done),'failures':len(fail),'ok':len(done)-len(fail),'bytes':sum(x.get('bytes',0) for x in done),'sha256':'see per-file checks'}
 open(OUT+'/batch_summary.json','w').write(json.dumps(agg,indent=2)+'\n')
 print(json.dumps(agg),flush=True)
if __name__=='__main__':main()
