import struct,hashlib
src=open('/tmp/dvlc0004_chunks.bin','rb').read()
assert src[:8]==b'DVLC0004'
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
out=bytearray(b'DVLM0004')+src[8:88]+b''.join(t)+b''.join(cl)+b''.join(pl)
h=hashlib.sha256(out).hexdigest()
print('inverse sha256',h)
assert h=='ede2920aa1a7ed927e958da3f153e357b687d7814888f4f27fbca148407e9ea9'
print('VALID inverse exact')
