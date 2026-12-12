import re,struct
# load cyclic perms
D=open('/tmp/d13mp002_sicm_cyclic.bin','rb').read();npn=struct.unpack_from('<I',D,12)[0]
P=[[ (struct.unpack_from('<Q',D,16+8*i)[0]>>(5*x))&31 for x in range(13)] for i in range(npn)]
# parse target rows into key -> record index
td=open('/tmp/target_rows_sicm0001.bin','rb').read();pos=0;tmap={};n=0
while pos<len(td):
 child,tno=struct.unpack_from('<II',td,pos);k=td[pos+8];pos+=10
 ms=list(struct.unpack_from('<'+'H'*k,td,pos));pos+=2*k
 tmap[(k,tuple(ms))]=n;n+=1
print('target parsed',n)
# certs
cd=open('/tmp/target_cyclic_certificates.bin','rb').read()
# sample rows
s=open('/home/ubuntu/attachments/eb785835-816d-4c2d-9b2e-8379cc28300f/CanonicalScale1000ChunkMatrix.lean').read()
rows=[([int(x) for x in m.group(1).split(',')],int(m.group(2))) for m in re.finditer(r'\(\[([0-9,]+)\],(\d+)\)',s)]
pairs=[(i,j) for i in range(13) for j in range(i+1,13)]
match=0;bigmatch=0;pairmatch=0;missing=[];diff=[]
for ri,(large,epacked) in enumerate(rows):
 key=(len(large),tuple(large))
 if key not in tmap:missing.append(ri);continue
 ti=tmap[key];pi,cpacked=struct.unpack_from('<HQ',cd,ti*10)
 p=P[pi]
 # completion object order: big rows then uncovered pairs in pair order
 colors=[]
 bigcolors=[(cpacked>>(5*i))&31 for i in range(len(large))]
 colors.extend(bigcolors)
 # Note certificate colors are in transformed frame but color value invariant; big rows order unchanged.
 implicit=[]
 for i,j in pairs:
  pm=(1<<i)|(1<<j)
  if not any(pm & ~x==0 for x in large):
   implicit.append((i,j,(p[i]+p[j])%13))
 colors.extend(c for _,_,c in implicit)
 ok=True;db=[];dp=[]
 for idx,c in enumerate(colors):
  ec=(epacked>>(4*idx))&15
  if ec!=c:
   ok=False
   if idx<len(large):db.append((idx,ec,c))
   else:dp.append((idx,ec,c))
 if ok:match+=1
 if not db:bigmatch+=1
 if not dp:pairmatch+=1
 if len(diff)<5 and not ok:diff.append((ri,ti,pi,db[:3],dp[:3]))
print('rows',len(rows),'missing',len(missing),'exact color match',match,'bigmatch',bigmatch,'pairmatch',pairmatch)
print('diff sample',diff)
