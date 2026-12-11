exec(open('/home/ubuntu/q12_bbcanonical.py').read())
cnt=0;C=collections.Counter();fails=[];t0=time.time()
for line in open('/home/ubuntu/exact5_extract/exact5_data/biglines_K5_d11.txt'):
 if line.split()[1].lower()!='1fff':continue
 bs,edges,gd,rep,inc,adj=data(parse(line));demand=[max(0,gd[v]-7) for v in range(13)]
 if not any(demand):continue
 high={v for v in range(13) if demand[v]>0};h=len(high);A=sorted(v for v in high if rep[v]==1);q=len(A)
 if h<7 or q not in (1,2):continue
 cnt+=1;col=color5(bs);forb=[set() for _ in range(13)]
 for bi,bl in enumerate(bs):
  for x in bl:forb[x].add(col[bi])
 w=solve_q12(adj,A,rep,forb);z=verify_q12(bs,adj,rep,A,forb,w) if w else (False,'none')
 C[(h,q,z[0])]+=1
 if not z[0] and len(fails)<20:fails.append((line.strip(),z))
 if cnt>=1000000:break
print('q12 bbcanonical FULL scan',C,'tested',cnt,'time',time.time()-t0)
for x in fails:print('FAIL',x)
