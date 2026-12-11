# independent residual11 hierarchical/full anchored CP scan
exec(open('/tmp/cpsat_hierarchical_anchor_test.py').read().split('rows=[]')[0])
import struct,multiprocessing as mp,time,pickle,os
rows=[]
for line in open('/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt'):
 p=line.split()
 if p[1]=='1fff':rows.append([int(x) for x in p[2:13]])
ext=open('/tmp/leafcensus/d11s13_leafpeel_extstream.bin','rb').read()
idxs=[]
for z in range(len(rows)):
 rec=ext[z*32:(z+1)*32];typ,resm,init,active,seq=struct.unpack_from('<IBBHQ',rec)
 if resm==11:idxs.append(z)
print('residual11 count',len(idxs),flush=True)
def job(z):
 rec=ext[z*32:(z+1)*32];typ,resm,init,active,seq=struct.unpack_from('<IBBHQ',rec)
 try:
  res,dt,xv,cv,ch,tp,pc=solve_hier(rows[z],seq,resm,2.0)
  return (z,str(res),dt,ch is not None)
 except Exception as e:return (z,'EXC:'+repr(e),0,False)
if __name__=='__main__':
 st=time.time();out=[]
 with mp.Pool(8) as p:
  for k,r in enumerate(p.imap_unordered(job,idxs,chunksize=20)):
   out.append(r)
   if (k+1)%1000==0:print('done',k+1,'time',round(time.time()-st,1),flush=True)
 from collections import Counter
 stat=Counter(r[1] for r in out);fails=[r for r in out if not r[3]]
 print('SUMMARY',stat,'fails',len(fails),fails[:30],'time',time.time()-st,flush=True)
 pickle.dump(out,open('/tmp/residual11_hier_scan.pkl','wb'))
