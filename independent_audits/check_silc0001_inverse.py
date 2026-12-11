import struct,hashlib
src=open('/tmp/silc0001_chunks.bin','rb').read()
assert src[:8]==b'SILC0001'
ns,E,R,P,W,WR,WP,res=struct.unpack_from('<8I',src,8)
bt=W//8;br=WR//8;bp=WP//8
t=[bytearray(bt) for _ in range(2)];cl=[bytearray(br) for _ in range(23)];pl=[bytearray(bp) for _ in range(52)]
pos=88
for c in range(W//4096):
 for z in range(2):
  t[z][512*c:512*(c+1)]=src[pos:pos+512];pos+=512
for c in range(WR//4096):
 for z in range(23):
  cl[z][512*c:512*(c+1)]=src[pos:pos+512];pos+=512
for c in range(WP//4096):
 for z in range(52):
  pl[z][512*c:512*(c+1)]=src[pos:pos+512];pos+=512
assert pos==len(src)
out=bytearray(b'SILM0001')+src[8:88]+b''.join(t)+b''.join(cl)+b''.join(pl)
h=hashlib.sha256(out).hexdigest()
print('inverse sha256',h)
assert h=='1d194cb3b32e8a392c9f35ed78e50f13d52079de747af9f2f8bf67ba0300fceb'
print('VALID inverse exact')
