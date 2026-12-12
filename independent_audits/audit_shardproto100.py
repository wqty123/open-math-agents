# independent bitstream audit: parse embedded witnessData and compare against SIPP recomputation + edge struct stream
import re,struct
p='/home/ubuntu/attachments/a7e3ed0b-8a04-4e62-9b16-17ed6780ba96/BenchShardProto100.lean'
s=open(p).read()
data=int(re.search(r'def witnessData : Nat := (0x[0-9a-f]+)',s).group(1),16)
n=2466;pos=0;lanes=[]
for k in range(n):
 enc=(data>>pos)&8191;pos+=13
 lanes.append(enc-1)
assert all(x<y for x,y in zip(lanes,lanes[1:])) and max(lanes)<4096
edgebits=pos
# recompute pass lanes independently from SIPP rows
sipp=open('/tmp/sipp0001_rows.bin','rb').read();rowstart=179116;chunk=100;cand=81
base=64+48*(rowstart+chunk*4096);out=[];parents=[]
for j in range(4096):
 q=base+48*j;rr=sipp[q:q+48]
 pi=struct.unpack_from('<I',rr,0)[0];ms=struct.unpack_from('<11H',rr,8)[:10];mb=rr[41];ism=struct.unpack_from('<H',rr,42)[0]
 deg=[sum((m>>v)&1 for m in ms) for v in range(13)]
 vs=[v for v in range(13) if cand>>v&1]
 bad=any((m&cand).bit_count()>1 for m in ms);cc=sum(deg[v] for v in vs);hit=any((ism>>i)&1 and (ms[i]&cand) for i in range(10))
 if (not bad) and (cc>mb or (cc==mb and not hit)):out.append(j);parents.append(pi)
print('positions_exact',out==lanes,'count',len(out))
# locate edge range and parse stream edges
chunks=open('/tmp/sicm0001_scanchunk_index.csv').read().splitlines()
import csv
r=next(r for r in csv.DictReader(open('/tmp/sicm0001_scanchunk_index.csv')) if r['lev']=='10' and r['mask']=='81' and r['chunk_in_batch']=='100')
es=int(r['edge_start']);ne=int(r['edges']);er=open('/tmp/sicm0001_edges.bin','rb').read()
assert ne==n
identity52=sum(i<<(4*i) for i in range(13))
def repack65(p52):return sum(((p52>>(4*i))&15)<<(5*i) for i in range(13))
stream=[]
for k in range(ne):
 off=24*(es+k);pid,cid,mask=struct.unpack_from('<IIH',er,off);typ=er[off+10];perm=struct.unpack_from('<Q',er,off+16)[0]
 if typ==0:sem=0;storechild=None;storeperm=None
 elif perm==identity52:sem=1;storechild=cid;storeperm=None
 else:sem=2;storechild=cid;storeperm=repack65(perm)
 stream.append((pid,sem,storechild,storeperm))
# parse compressed records
recs=[]
for k in range(n):
 typ=(data>>pos)&3
 q=pos+2
 if typ==0:
  child=None;perm=None;pos=q
 elif typ==1:
  child=(data>>q)&((1<<24)-1);pos=q+24;perm=None
 elif typ==2:
  child=(data>>q)&((1<<24)-1)
  perm=(data>>(q+24))&((1<<65)-1);pos=q+24+65
 else: raise AssertionError('type3')
 recs.append((typ,child,perm))
# compare parent lane mapping and record fields
parentok=all(pid==parents[k] for k,(pid,_,_,_) in enumerate(stream))
recok=all((stream[k][1],stream[k][2],stream[k][3])==recs[k] for k in range(n))
print('parent_order_exact',parentok,'records_exact',recok,'endbits',pos,'bytes',(pos+7)//8,'declared_edgebits',edgebits)
print('typecounts', {t:sum(1 for x in recs if x[0]==t) for t in (0,1,2)})
# validate bit 65 permutation uniqueness for type2
print('permvalid', all(sum(1 for i in range(13) if ((perm>>(5*i))&31)==v)==1 for typ,ch,perm in recs if typ==2 for v in range(13)))
