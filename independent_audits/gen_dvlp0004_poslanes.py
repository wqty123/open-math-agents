import struct,hashlib
src='/tmp/dvwm0004_edgepos.bin';outp='/tmp/dvlp0004_poslanes.bin'
b=open(src,'rb').read();assert b[:8]==b'DVEP0004'
E,bits,z1,z2=struct.unpack_from('<4I',b,8)
pos=struct.unpack_from('<'+'I'*E,b,24)
W=(E+4095)//4096*4096
planes=[bytearray(W//8) for _ in range(20)]
for q,p in enumerate(pos):
 byte=q//8;bit=1<<(q%8)
 for z in range(20):
  if (p>>z)&1:planes[z][byte]|=bit
out=bytearray(b'DVLP0004')
out+=struct.pack('<IIIIII',E,20,W,12,8,0)
out+=bytes(88-len(out))
for c in range(W//4096):
 for z in range(20):out+=planes[z][512*c:512*(c+1)]
open(outp,'wb').write(out)
print('size',len(out),'sha256',hashlib.sha256(out).hexdigest(),'E',E,'W',W,'chunks',W//4096)
