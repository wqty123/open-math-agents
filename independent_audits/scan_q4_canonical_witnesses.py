exec(open('/home/ubuntu/canonical_witness.py').read())
cnt=0;C=collections.Counter();fails=[];t0=time.time()
for line in open('/home/ubuntu/exact5_extract/exact5_data/biglines_K5_d11.txt'):
 if line.split()[1].lower()!='1fff':continue
 bs,edges,gd,rep,inc,adj=data(parse(line));demand=[max(0,gd[v]-7) for v in range(13)]
 if not any(demand):continue
 high={v for v in range(13) if demand[v]>0};h=len(high);A=sorted(v for v in high if rep[v]==1);q=len(A)
 if h<7 or q!=4:continue
 cnt+=1;w=find_q4_witness(bs,adj,rep,A,limit=5)
 z=verify_cycle_witness(bs,rep,adj,w) if w else (False,'none')
 C[(h,z[0])]+=1
 if not z[0] and len(fails)<20:fails.append((line.strip(),z))
print('full q4 canonical witness scan',C,'tested',cnt,'time',time.time()-t0)
for x in fails:print('FAIL',x)
