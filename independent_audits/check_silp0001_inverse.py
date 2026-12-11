import struct,hashlib
lanes=open('/tmp/silp0001_poslanes.bin','rb').read()
assert lanes[:8]==b'SILP0001'
E,bits,W,split,high,res=struct.unpack_from('<6I',lanes,8)
pos88=88; planes=[]
for c in range(W//4096):
 for z in range(20):
  planes.append((c,z,lanes[pos88:pos88+512]));pos88+=512
assert pos88==len(lanes)
vals=[]
for c in range(W//4096):
 width=min(4096,W-4096*c)
 for q in range(width):
  v=0
  for z in range(20):
   chunk=planes[c*20+z][2]
   if chunk[q//8]>>(q%8)&1:v|=1<<z
  vals.append(v)
vals=vals[:E]
raw=open('/tmp/sicm0001_edgepos.bin','rb').read();n=struct.unpack_from('<I',raw,8)[0]
want=list(struct.unpack_from('<'+'I'*n,raw,24))
print('decoded',len(vals),'errors',sum(a!=b for a,b in zip(vals,want)),'max',max(vals))
assert vals==want
print('VALID inverse exact')
