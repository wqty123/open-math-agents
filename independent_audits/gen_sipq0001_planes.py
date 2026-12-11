import struct,csv,hashlib
rb=open('/tmp/sipp0001_rows.bin','rb').read();assert rb[:8]==b'SIPP0001'
R,G=struct.unpack_from('<II',rb,8)
gs=list(csv.DictReader(open('/tmp/sipp0001_groups.csv')))
assert len(gs)==G
widths=[((int(g['rows'])+4095)//4096)*4096 for g in gs]
W=sum(widths);C=sum(w//4096 for w in widths);bits=237
planes=[bytearray(512) for _ in range(C*bits)]
po=0
for gi,g in enumerate(gs):
 st=int(g['start']);n=int(g['rows']);w=widths[gi]
 for c in range(w//4096):
  lanes=min(4096,n-4096*c)
  for q in range(max(0,lanes)):
   off=64+48*(st+4096*c+q)
   row=rb[off:off+48]
   state=struct.unpack_from('<I',row,0)[0];cost=row[4];msz=row[5];mb=row[41];ism=struct.unpack_from('<H',row,42)[0];tied=struct.unpack_from('<H',row,44)[0]
   masks=struct.unpack_from('<11H',row,8);ics=row[30:41]
   vals=[]
   vals += [(state>>z)&1 for z in range(23)]
   vals += [(cost>>z)&1 for z in range(5)]
   vals += [(msz>>z)&1 for z in range(3)]
   for i in range(11):vals += [(masks[i]>>x)&1 for x in range(13)]
   for i in range(11):vals += [(ics[i]>>z)&1 for z in range(4)]
   vals += [(mb>>z)&1 for z in range(4)]
   vals += [(ism>>z)&1 for z in range(11)]
   vals += [(tied>>z)&1 for z in range(4)]
   assert len(vals)==bits
   byte=q//8;bit=1<<(q%8)
   base=(po+c)*bits
   for z,v in enumerate(vals):
    if v:planes[base+z][byte]|=bit
 po+=w//4096
out=bytearray(b'SIPQ0001')+struct.pack('<8I',R,G,W,bits,C,0,0,0)
out+=bytes(88-len(out))
for p in planes:out+=p
open('/tmp/sipq0001_parentplanes.bin','wb').write(out)
print('size',len(out),'sha256',hashlib.sha256(out).hexdigest(),'rows',R,'width',W,'chunks',C,'bits',bits)
