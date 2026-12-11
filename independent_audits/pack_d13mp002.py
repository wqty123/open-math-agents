import sys,struct,hashlib
inp=sys.argv[1]
outpath=sys.argv[2]
ent=open(inp,'rb').read();n=len(ent)//10
psb=open('/tmp/d13g1264_perms.bin','rb').read();np=len(psb)//13
out=bytearray(b'D13MP002')
out+=struct.pack('<II',n,np)
for z in range(np):
 p=psb[13*z:13*z+13];w=sum(p[x]<<(5*x) for x in range(13));out+=struct.pack('<Q',w)
esc=0;payload=bytearray()
for pos in range(0,len(ent),10):
 idx=struct.unpack_from('<H',ent,pos)[0]
 if idx<255:payload.append(idx)
 else:payload.append(255);payload+=struct.pack('<H',idx);esc+=1
out+=payload
open(outpath,'wb').write(out)
print('packed rows',n,'perms',np,'escapes',esc,'size',len(out),'sha256',hashlib.sha256(out).hexdigest())
