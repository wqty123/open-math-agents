import struct,sys,hashlib
inp,outp=sys.argv[1:3]
perms=open('/tmp/d13g1264_perms.bin','rb').read()
ps=[perms[i:i+13] for i in range(0,len(perms),13)]
out=bytearray(b'D13MP003')
# placeholder rows filled later
out+=struct.pack('<II',0,len(ps))
for p in ps:
 w=sum(p[x]<<(5*x) for x in range(13))
 out+=struct.pack('<Q',w)
n=0
with open(inp,'rb') as f:
 while True:
  b=f.read(10)
  if not b:break
  idx,packed=struct.unpack('<HQ',b)
  out+=struct.pack('<H',idx)
  n+=1
struct.pack_into('<I',out,8,n)
open(outp,'wb').write(out)
print('packed rows',n,'perms',len(ps),'size',len(out),'sha256',hashlib.sha256(out).hexdigest())
