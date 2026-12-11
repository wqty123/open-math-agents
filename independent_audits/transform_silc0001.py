import struct,hashlib
src='/tmp/silm0001_lanes.bin';outp='/tmp/silc0001_chunks.bin'
b=open(src,'rb').read()
assert b[:8]==b'SILM0001'
ns,E,R,P,W,WR,WP,res=struct.unpack_from('<8I',b,8)
assert W%4096==WR%4096==WP%4096==0
off=88;bt=W//8;br=WR//8;bp=WP//8
t=[]
for z in range(2):t.append(b[off+z*bt:off+(z+1)*bt])
off+=2*bt
cl=[]
for z in range(23):cl.append(b[off+z*br:off+(z+1)*br])
off+=23*br
pl=[]
for z in range(52):pl.append(b[off+z*bp:off+(z+1)*bp])
off+=52*bp
assert off==len(b)
out=bytearray(b'SILC0001')+b[8:88]
for c in range(W//4096):
 for z in range(2):out+=t[z][512*c:512*(c+1)]
for c in range(WR//4096):
 for z in range(23):out+=cl[z][512*c:512*(c+1)]
for c in range(WP//4096):
 for z in range(52):out+=pl[z][512*c:512*(c+1)]
open(outp,'wb').write(out)
print('size',len(out),'sha256',hashlib.sha256(out).hexdigest(),'chunks',W//4096,WR//4096,WP//4096)
