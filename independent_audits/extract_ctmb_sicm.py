import struct,hashlib
tr='/tmp/target_rows_sicm0001.bin';ent='/tmp/d13mcgreedy_sicm_entries.bin';permp='/tmp/d13g1264_perms.bin'
psb=open(permp,'rb').read();perms=[]
for z in range(len(psb)//13):
 p=psb[13*z:13*z+13];perms.append(sum(p[x]<<(5*x) for x in range(13)))
def rows():
 b=open(tr,'rb').read();pos=0
 while pos<len(b):
  gi,no=struct.unpack_from('<II',b,pos);k=b[pos+8];pos+=10
  ms=list(struct.unpack_from('<%dH'%k,b,pos));pos+=2*k
  yield gi,no,k,ms
def emit(outp,wantk,startord=0):
 entb=open(ent,'rb').read();out=bytearray(b'CTMB001 ')+struct.pack('<6I',4096,4096,startord,13,11,64)+bytes(32)
 n=0;ordi=-1
 for gi,no,k,ms in rows():
  ordi+=1
  if k!=wantk or ordi<startord:continue
  if n>=4096:break
  pi,packed=struct.unpack_from('<HQ',entb,10*ordi)
  rec=bytearray(64);struct.pack_into('<II',rec,0,gi,no);rec[8]=k;struct.pack_into('<H',rec,10,pi);struct.pack_into('<Q',rec,16,perms[pi]);struct.pack_into('<Q',rec,24,packed)
  zpad=list(ms)+[0]*(11-k);struct.pack_into('<11H',rec,32,*zpad)
  out+=rec;n+=1
 assert n==4096
 open(outp,'wb').write(out)
 print(outp,'n',n,'sha256',hashlib.sha256(out).hexdigest(),'size',len(out))
emit('/tmp/ctmb001_sicm_k6_first4096.bin',6,0)
# first k11 ordinal
ordi=-1;first=None
for gi,no,k,ms in rows():
 ordi+=1
 if k==11:first=ordi;break
print('firstk11',first)
emit('/tmp/ctmb001_sicm_k11_first4096.bin',11,first)
