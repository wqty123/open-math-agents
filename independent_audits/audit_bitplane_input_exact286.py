import re,struct
p='/home/ubuntu/attachments/9f5cd0d1-b11f-4335-8438-e8061fb24511/BenchGenericScan286Exact.lean'
s=open(p).read()
consts={m.group(1):(int(m.group(2),16) if m.group(2)!='0' else 0) for m in re.finditer(r'def ((?:l|d|mb|am)[A-Za-z0-9_]*) : Nat := (0x[0-9a-f]+|0)\n',s)}
def val(name):return consts[name]
sipp=open('/tmp/sipp0001_rows.bin','rb').read();rowstart=179116;chunk=3
bad=[];total=0
for j in range(4096):
 q=64+48*(rowstart+chunk*4096+j);rr=sipp[q:q+48]
 ms=struct.unpack_from('<11H',rr,8)[:10];mb=rr[41];ism=struct.unpack_from('<H',rr,42)[0]
 deg=[sum((m>>v)&1 for m in ms) for v in range(13)]
 bit=1<<j
 for i,m in enumerate(ms):
  for v in range(13):
   total+=1
   if bool(val(f'l{i}_{v}')&bit)!=bool((m>>v)&1):bad.append(('l',i,v,j))
 for v,d in enumerate(deg):
  for k in range(4):
   total+=1
   if bool(val(f'd{v}_{k}')&bit)!=bool((d>>k)&1):bad.append(('d',v,k,j,d))
 for k in range(4):
  total+=1
  if bool(val(f'mb{k}')&bit)!=bool((mb>>k)&1):bad.append(('mb',k,j,mb))
 for i in range(10):
  total+=1
  if bool(val(f'am{i}')&bit)!=bool((ism>>i)&1):bad.append(('am',i,j,ism))
print('input plane bits checked',total,'bad',len(bad),'detail',bad[:10])
