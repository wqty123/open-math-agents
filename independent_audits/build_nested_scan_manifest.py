import struct,json,hashlib,os,collections,zlib
CAP=4096
SRC='/tmp/e19scanprod/manifest_cap12288'
OUT='/tmp/e19scanprod/manifest_cap12288_scan4096nested'
os.makedirs(OUT,exist_ok=True)
# assignments: ordinal,support,key
b=open('/tmp/minparent_modpoly3_assignments.bin','rb').read(); rows=[]
for z in range(len(b)//24):
 o,sp,hi,pad,lo=struct.unpack_from('<IIIIQ',b,24*z);rows.append((o,sp,(hi<<64)|lo))
keyof={o:k for o,s,k in rows}
big=[json.loads(x) for x in open(SRC+'/shards.jsonl')]
bigord=struct.unpack('<'+str(os.path.getsize(SRC+'/ordinals_u32.bin')//4)+'I',open(SRC+'/ordinals_u32.bin','rb').read())
keyspec=big[0]['key_spec'];out=[];blob=[];off=0
TOP=4058283696216101355520
for bs in big:
 arr=list(bigord[bs['ordinal_offset']:bs['ordinal_offset']+bs['row_count']])
 # group consecutive equal keys in this shard
 groups=[]
 for o in arr:
  k=keyof[o]
  if not groups or groups[-1][0]!=k:groups.append((k,[]))
  groups[-1][1].append(o)
 chunks=[];cur=[];cnt=0
 for k,g in groups:
  if len(g)>CAP:raise Exception(('key too wide',k,len(g)))
  if cnt and cnt+len(g)>CAP:
   chunks.append(cur);cur=[];cnt=0
  cur.append((k,g));cnt+=len(g)
 if cur:chunks.append(cur)
 for ix,ch in enumerate(chunks):
  lo=bs['lo'] if ix==0 else ch[0][0]
  hi=bs['hi'] if ix==len(chunks)-1 else chunks[ix+1][0][0]
  sub=[o for k,g in ch for o in g]
  crc=zlib.crc32(struct.pack('<'+str(len(sub))+'I',*sub))
  out.append({'shard':len(out),'kind':'scan_minparent_modpoly3_nested12288','support':bs['support'],'parent12288_shard':bs['shard'],'subshard':ix,'subshards_in_parent':len(chunks),'lo':lo,'hi':hi,'key_spec':keyspec,'ordinal_offset':off,'row_count':len(sub),'key_count':len(ch),'ordinals_crc32':crc,'capacity':CAP})
  blob.extend(sub);off+=len(sub)
pack=struct.pack('<'+str(len(blob))+'I',*blob)
open(OUT+'/ordinals_u32.bin','wb').write(pack)
open(OUT+'/shards.jsonl','w').write(''.join(json.dumps(x,separators=(',',':'))+'\n' for x in out))
summary={'schema':'erdos19-scan-minparent-modpoly3-cap4096-nested-in-coloring-cap12288-v1','row_count':len(rows),'shard_count':len(out),'scan_cap':4096,'parent_coloring_cap':12288,'ordinals_u32_sha256':hashlib.sha256(pack).hexdigest(),'assignments_sha256':hashlib.sha256(b).hexdigest(),'target_rows_sha256':hashlib.sha256(open('/tmp/target_rows_sicm0001.bin','rb').read()).hexdigest(),'support12_shards':sum(1 for x in out if x['support']==12),'support13_shards':sum(1 for x in out if x['support']==13),'max_rows':max(x['row_count'] for x in out),'min_rows':min(x['row_count'] for x in out),'max_subshards_in_parent':max(x['subshards_in_parent'] for x in out)}
open(OUT+'/summary.json','w').write(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary))
