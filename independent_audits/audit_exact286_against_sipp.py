import re,struct,sys
p='/home/ubuntu/attachments/9f5cd0d1-b11f-4335-8438-e8061fb24511/BenchGenericScan286Exact.lean'
s=open(p).read()
cands=[int(x) for x in re.search(r'def cands : List Nat := \[(.*?)\]',s).group(1).split(',')]
exps={int(m.group(1)):int(m.group(2),16) for m in re.finditer(r'def exp_(\d+) : Nat := (0x[0-9a-f]+)',s)}
print('cands',len(cands),'exps',len(exps),'missing',len(set(cands)-set(exps)))
sipp=open('/tmp/sipp0001_rows.bin','rb').read();rowstart=179116;chunk=3;base=64+48*(rowstart+chunk*4096)
# pre-load rows
rows=[]
for j in range(4096):
 q=base+48*j;rr=sipp[q:q+48]
 ms=struct.unpack_from('<11H',rr,8)[:10];mb=rr[41];ism=struct.unpack_from('<H',rr,42)[0]
 deg=[sum((m>>v)&1 for m in ms) for v in range(13)]
 rows.append((ms,mb,ism,deg))
badc=[]
totalbits=0
for ci,cand in enumerate(cands):
 vs=[v for v in range(13) if cand>>v&1]
 got=0
 for j,(ms,mb,ism,deg) in enumerate(rows):
  bad=False;cc=0;hit=False
  for v in vs:cc+=deg[v]
  for m in ms:
   if (m&cand).bit_count()>1:bad=True;break
  if not bad:
   for i,m in enumerate(ms):
    if ((ism>>i)&1) and (m&cand):hit=True;break
  if (not bad) and (cc>mb or (cc==mb and not hit)):got|=1<<j
 exp=exps[cand]
 totalbits+=exp.bit_count()
 if got!=exp:
  badc.append((cand,(got^exp).bit_count(),got.bit_count(),exp.bit_count()))
print('exact',len(cands)-len(badc),'bad',len(badc),'total_pass_bits',totalbits)
print('bad detail',badc[:10])
