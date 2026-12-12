#!/usr/bin/env python3
import json,subprocess,time,sys,os,hashlib,re,concurrent.futures
PROD='/home/ubuntu/coloring_prod_minparent_cap12288'
MAN='/home/ubuntu/coloring_shards_minparent_modpoly3_cap12288_20261213'
workers=int(sys.argv[1]) if len(sys.argv)>1 else 2
manifest=[json.loads(x) for x in open(MAN+'/shards.jsonl')]
gen='/home/ubuntu/cycgen/gen_coloring_leaf_rankmux.py'
stripper='/tmp/strip_only.py'
packer='/tmp/pack_runs_in_lean.py'
CAP=512*1024

def oversize_failures():
 out=[]
 for x in manifest:
  sid=x['shard']; p=f'{PROD}/checks/shard{sid:05d}.json'
  if not os.path.exists(p):continue
  try:q=json.load(open(p))
  except:continue
  e=q.get('local_check',{}).get('stderr','')
  if q.get('local_check',{}).get('verdict')=='generator_failed' and 'exceeds 512KiB' in e:
   out.append(sid)
 return out

def one(x):
 sid=x['shard']; lp=f'{PROD}/leaves/shard{sid:05d}.lean'; tmp=f'{PROD}/tmp/fb{sid:05d}.lean'; chk=f'{PROD}/checks/shard{sid:05d}.json'
 ordfile=f"{PROD}/ordinals/shard{sid:05d}.txt"
 try:
  t0=time.time()
  subprocess.run(['python3',gen,tmp,'--ordinals',ordfile,'--allow-oversize'],check=True,capture_output=True,text=True)
  stripped=tmp+'.stripped.lean'; packed=tmp+'.packed.lean'
  subprocess.run(['python3',stripper,tmp,stripped],check=True,capture_output=True,text=True)
  subprocess.run(['python3',packer,stripped,packed],check=True,capture_output=True,text=True)
  # small provenance comments (raw cap-safe); authoritative registry remains external
  src=open(packed).read()
  try:
   gm=json.load(open(tmp+'.manifest.json'))
   lanehash=gm.get('ordinals_sha256','')
  except: lanehash=''
  datahash=hashlib.sha256(open(ordfile,'rb').read()).hexdigest()
  prefix='-- coloring fallback rankmux packed cap12288\n'
  if lanehash: prefix+=f'-- manifest.ordinals_sha256: {lanehash}\n'
  prefix+=f'-- source_ordinals_sha256: {datahash}\n'
  open(lp,'w').write(prefix+src)
  sz=os.path.getsize(lp)
  if sz>=CAP:raise RuntimeError(f'fallback leaf exceeds 512KiB lint cap: {sz} bytes')
  gen_secs=time.time()-t0
  at=f'{PROD}/tmp/shard{sid:05d}.fb.axioms.lean'; shutilcmd='cp'
  subprocess.run(['cp',lp,at],check=True)
  with open(at,'a') as f:f.write('\n#print axioms shardCatalog_properColoring\n')
  t=time.time();res=subprocess.run(['lake','env','lean',at],cwd='/home/ubuntu/workproof/mathlib_bridge_3e033b01/mathlib_bridge',capture_output=True,text=True,timeout=1500);el=time.time()-t
  verdict='rc0' if res.returncode==0 else f'rc{res.returncode}'
  out={'path':lp,'shard':sid,'rows':x['row_count'],'support':x['support'],'lo':x['lo'],'hi':x['hi'],'key_count':x['key_count'],'hard_row_count':x['hard_row_count'],'maxK':x['maxK'],'ordinals':ordfile,'generator':'gen_coloring_leaf_rankmux.py+strip_comments+pack_runs_in_lean.py','kind':'coloring_keycomplete_minparent_modpoly3_rankmux_packed','bytes':sz,'data_hash':datahash,'lean_sha256':hashlib.sha256(open(lp,'rb').read()).hexdigest(),'gen_secs':gen_secs,'compile_secs':el,'local_check':{'verdict':verdict,'stdout_tail':res.stdout[-1000:],'stderr_tail':res.stderr[-2000:]}}
 except Exception as e:
  out={'path':lp,'shard':sid,'local_check':{'verdict':'generator_failed','stderr':str(e)}}
 json.dump(out,open(chk,'w'),indent=2)
 return sid,out['local_check']['verdict'],out.get('bytes')

sids=oversize_failures();print('fallback_candidates',len(sids),sids[:20],flush=True)
start=time.time();results=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
 for r in ex.map(one,[manifest[i] for i in sids]):
  results.append(r);print(len(results),'/',len(sids),'shard',r[0],r[1],r[2],flush=True)
end={'schema':'erdos19-coloring-fallback-rankmux-packed-cap12288-v1','count':len(results),'failures':sum(1 for x in results if x[1]!='rc0'),'ok':sum(1 for x in results if x[1]=='rc0'),'secs':time.time()-start}
print(json.dumps(end),flush=True)
open(f'{PROD}/fallback_batch.json','w').write(json.dumps(end))
