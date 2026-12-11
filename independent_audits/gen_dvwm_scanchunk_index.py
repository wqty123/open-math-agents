import struct,csv,hashlib
b=open('/tmp/dvwm0004_edgepos.bin','rb').read();E=struct.unpack_from('<I',b,8)[0]
pos=struct.unpack_from('<'+'I'*E,b,24)
rows=list(csv.DictReader(open('/tmp/dvwm0004_batch_index.csv')))
out=[];g=0;tots=0;tote=0
for bi,r in enumerate(rows):
 active=int(r['active']);st=int(r['edge_start']);ac=int(r['accepted']);ss=int(r['scan_start'])
 if not active:continue
 ep=pos[st:st+ac];j=0
 for c in range((active+4095)//4096):
  lanes=min(4096,active-4096*c);k=j
  while k<len(ep) and (ep[k]>>12)==c:k+=1
  cnt=k-j
  out.append(f"{g},{bi},{r['lev']},{r['sz']},{r['cidx']},{r['mask']},{c},{ss+4096*c},{lanes},{st+j},{cnt}\n")
  tots+=lanes;tote+=cnt;j=k;g+=1
 assert j==len(ep)
p='/tmp/dvwm0004_scanchunk_index.csv'
with open(p,'w') as f:
 f.write('gchunk,batch_row,lev,sz,cidx,mask,chunk_in_batch,scan_start,lanes,edge_start,edges\n')
 f.writelines(out)
print('chunks',g,'lanes',tots,'edges',tote,'sha256',hashlib.sha256(open(p,'rb').read()).hexdigest())
