import struct,csv,hashlib
rb=open('/tmp/sipp0001_rows.bin','rb').read();assert rb[:8]==b'SIPP0001'
gs=list(csv.DictReader(open('/tmp/sipp0001_groups.csv')))
g=next(x for x in gs if x['lev']=='10' and x['sz']=='3')
st=int(g['start']);n=4096;tm=145
out=bytearray(b'SISB001 ')+struct.pack('<12I',n,10,3,32,tm,40,0,0,0,0,0,0)
out+=bytes(64-len(out))
decisions=[]
for q in range(n):
 off=64+48*(st+q);row=rb[off:off+48]
 state=struct.unpack_from('<I',row,0)[0];cost=row[4];mb=row[41];ism=struct.unpack_from('<H',row,42)[0]
 masks=struct.unpack_from('<11H',row,8);ics=list(row[30:41])
 inter=[1 if masks[i]&tm else 0 for i in range(10)]
 bad=any(((masks[i]&tm).bit_count()>1) for i in range(10))
 legal=(not bad and cost+2<=23)
 cc=sum(inter);hit=any(inter[i] and (ism>>i)&1 for i in range(10))
 pas=(cc>mb) or (cc==mb and not hit)
 dec=(1 if not legal else (3 if pas else 2))
 decisions.append(dec)
 rec=bytearray(40);rec[0]=cost;rec[1]=dec;rec[2]=10
 struct.pack_into('<10H',rec,4,*masks[:10])
 rec[24:34]=bytes(ics[:10]);rec[34]=mb;struct.pack_into('<H',rec,35,ism)
 out+=rec
open('/tmp/sisb001_si_l10_s3_mask145_first4096.bin','wb').write(out)
# compare accept positions with edgepos mask145 batch
br=list(csv.DictReader(open('/tmp/sicm0001_batch_index.csv')))
bi,r=next((i,x) for i,x in enumerate(br) if x['lev']=='10' and x['sz']=='3' and x['mask']=='145')
epb=open('/tmp/sicm0001_edgepos.bin','rb').read();E=struct.unpack_from('<I',epb,8)[0];pos=struct.unpack_from('<'+'I'*E,epb,24)
es=int(r['edge_start']);ac=int(r['accepted']);ps=pos[es:es+ac]
first=[p for p in ps if p<4096]
acc=sum(d==3 for d in decisions);rej=sum(d==2 for d in decisions);ill=sum(d==1 for d in decisions)
print('rows',n,'illegal',ill,'reject',rej,'accept',acc,'streamfirst4096',len(first),'mismatch',acc-len(first),'sha256',hashlib.sha256(out).hexdigest())
print('batchrow',bi,'cidx',r['cidx'],'accepted',ac,'firstpositionsmonotone',all(y>x for x,y in zip(first,first[1:])))
