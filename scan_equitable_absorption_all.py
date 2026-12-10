exec(open('/tmp/scan_equitable_colorings.py').read().split('\ndef main')[0])
exec(open('/tmp/scan_strong_absorb.py').read().split('\ndef one')[0])
import collections,time,multiprocessing as mp

def jobone(job):
 idx,d,ms=job
 base=graphcolor(ms,6);k=6 if base else 7
 col=eqcolor(ms,k)
 if col is None:return (idx,'noeq',k)
 st=solve_abs(ms,col,k,12-k,1)
 return (idx,str(st),k)
def main():
 rows=[]
 for d in [6,7,8,9,10,11]:
  for line in open(f'/tmp/chromenum/chrom6_biglines_d{d}.txt'):
   z=line.split();rows.append((d,list(map(int,z[2:]))))
 jobs=[(i,d,ms) for i,(d,ms) in enumerate(rows)];t=time.time()
 with mp.Pool(8) as p:outs=p.map(jobone,jobs,chunksize=10)
 co=collections.Counter((o[1],o[2]) for o in outs)
 print('rows',len(rows),'co',co,'time',time.time()-t,'bad',[o for o in outs if o[1] not in ('CpSolverStatus.OPTIMAL','CpSolverStatus.FEASIBLE')][:20])
if __name__=='__main__':main()
