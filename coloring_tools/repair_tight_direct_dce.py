#!/usr/bin/env python3
import json,subprocess,time,sys,os,hashlib,concurrent.futures,re
PROD='/home/ubuntu/coloring_prod_minparent_cap12288'
MAN='/home/ubuntu/coloring_shards_minparent_modpoly3_cap12288_20261213'
workers=int(sys.argv[1]) if len(sys.argv)>1 else 6
manifest=[json.loads(x) for x in open(MAN+'/shards.jsonl')]
gen='/home/ubuntu/cycgen/gen_coloring_leaf_compressed.py'
stripper='/home/ubuntu/cycgen/strip_lean_comments.py'
dcescript='/home/ubuntu/cycgen/dce_lean_decls.py'
CAP=512*1024
ROOTS=['shardCatalog_properColoring','properColoring_conjunct_of_subset']

def candidates():
 out=[]
 cap=512*1024
 for x in manifest:
  sid=x['shard'];p=f'{PROD}/checks/shard{sid:05d}.json';lp=f'{PROD}/leaves/shard{sid:05d}.lean'
  if not os.path.exists(p) or not os.path.exists(lp):continue
  try:q=json.load(open(p))
  except:continue
  margin=cap-os.path.getsize(lp)
  if q.get('local_check',{}).get('verdict')=='rc0' and q.get('kind')=='coloring_keycomplete_minparent_modpoly3' and margin<16384:
   out.append(sid)
 return out

def one(x):
 sid=x['shard'];lp=f'{PROD}/leaves/shard{sid:05d}.lean';tmp=f'{PROD}/tmp/dd{sid:05d}.lean';chk=f'{PROD}/checks/shard{sid:05d}.json';ordfile=f'{PROD}/ordinals/shard{sid:05d}.txt'
 try:
  t0=time.time();subprocess.run(['python3',gen,tmp,'--ordinals',ordfile,'--allow-oversize'],check=True,capture_output=True,text=True)
  stripped=tmp+'.stripped.lean';dceout=tmp+'.dce.lean'
  subprocess.run(['python3',stripper,tmp,stripped],check=True,capture_output=True,text=True)
  subprocess.run(['python3',dcescript,stripped,dceout]+ROOTS,check=True,capture_output=True,text=True)
  datahash=hashlib.sha256(open(ordfile,'rb').read()).hexdigest()
  # lane order is source manifest order for the direct compressed generator
  lanehash=hashlib.sha256(open(ordfile,'rb').read()).hexdigest()
  prefix='-- coloring fallback direct compressed dce cap12288\n'+f'-- manifest.ordinals_sha256: {lanehash}\n-- source_ordinals_sha256: {datahash}\n'
  finalsrc=prefix+open(dceout).read();finaltmp=tmp+'.final.lean';open(finaltmp,'w').write(finalsrc)
  sz=os.path.getsize(finaltmp)
  if sz>=CAP:raise RuntimeError(f'direct dce leaf exceeds 512KiB lint cap: {sz} bytes')
  at=f'{PROD}/tmp/shard{sid:05d}.dd.axioms.lean';subprocess.run(['cp',finaltmp,at],check=True)
  with open(at,'a') as f:f.write('\n#print axioms shardCatalog_properColoring\n')
  res=subprocess.run(['lake','env','lean',at],cwd='/home/ubuntu/workproof/mathlib_bridge_3e033b01/mathlib_bridge',capture_output=True,text=True,timeout=1500);el=time.time()-t0
  if res.returncode!=0:raise RuntimeError('direct dce compile rc'+str(res.returncode)+': '+res.stderr[-1000:])
  subprocess.run(['cp',finaltmp,lp],check=True)
  out={'path':lp,'shard':sid,'rows':x['row_count'],'support':x['support'],'lo':x['lo'],'hi':x['hi'],'key_count':x['key_count'],'hard_row_count':x['hard_row_count'],'maxK':x['maxK'],'ordinals':ordfile,'generator':'gen_coloring_leaf_compressed.py+strip_comments+dce','kind':'coloring_keycomplete_minparent_modpoly3_direct_dce','bytes':sz,'data_hash':datahash,'lean_sha256':hashlib.sha256(open(lp,'rb').read()).hexdigest(),'compile_secs':el,'local_check':{'verdict':'rc0','stdout_tail':res.stdout[-1000:],'stderr_tail':res.stderr[-2000:]}}
 except Exception as e:out={'path':lp,'shard':sid,'local_check':{'verdict':'generator_failed','stderr':str(e)}}
 json.dump(out,open(chk,'w'),indent=2)
 return sid,out['local_check']['verdict'],out.get('bytes')
sids=candidates();print('tight_direct_dce_candidates',len(sids),sids[:20],flush=True)
start=time.time();results=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
 for r in ex.map(one,[manifest[i] for i in sids]):
  results.append(r);print(len(results),'/',len(sids),'shard',r[0],r[1],r[2],flush=True)
end={'schema':'erdos19-coloring-repair-tight-direct-dce-cap12288-v1','count':len(results),'failures':sum(1 for x in results if x[1]!='rc0'),'ok':sum(1 for x in results if x[1]=='rc0'),'secs':time.time()-start}
print(json.dumps(end),flush=True);open(f'{PROD}/fallback_direct_dce_batch.json','w').write(json.dumps(end))
