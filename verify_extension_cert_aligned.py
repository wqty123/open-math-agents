import json,itertools,sys
bad=[];tot=0;cores=0
fn=sys.argv[1] if len(sys.argv)>1 else '/tmp/extension_cert_aligned.jsonl'
for ln,line in enumerate(open(fn),1):
 w=json.loads(line);cores+=1;n=w['n'];caps=w['caps'];key=list(map(int,w['key'].split()))
 if w.get('coreblocks')!=key:bad.append((ln,'coreblocks_key_mismatch'))
 # reconstruct witness-label blocks from clique cover/private padding
 blocks=[0]*n;pt=0
 for cm in w['cliques']:
  for i in range(n):
   if cm>>i&1:blocks[i]|=1<<pt
  pt+=1
 for i in range(n):
  while blocks[i].bit_count()<caps[i]:blocks[i]|=1<<pt;pt+=1
 if sorted(blocks)==key:bad.append((ln,'unexpected_already_canonical_or_input_mismatch'))
 def hask6(ms):
  for z in itertools.combinations(range(len(ms)),6):
   if all(ms[i]&ms[j] for i,j in itertools.combinations(z,2)):return True
  return False
 def valid(core,t):
  union=0
  for b in core:union|=b
  return all((t&b).bit_count()<=1 for b in core) and not hask6(core+[t]) and (union|t).bit_count() in (12,13)
 for t in w['witness_extensions']:
  tot+=1
  if not valid(sorted(blocks),t):bad.append((ln,'bad_witness_extension',t))
 for t in w['extensions']:
  if not valid(key,t):bad.append((ln,'bad_aligned_extension',t))
 if len(w['extensions'])!=len(w['witness_extensions']):bad.append((ln,'extension_count_mismatch'))
print('cores',cores,'extensions',tot,'bad',len(bad))
if bad:
 print(*bad[:10],sep='\n');sys.exit(1)
