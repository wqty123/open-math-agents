import json,time
from multiprocessing import Pool
from ortools.sat.python import cp_model

def job(line):
 a=line.split();si=int(a[0]);cand=int(a[1]);ms=[int(y) for y in a[2:]];K=len(ms)
 covered=set()
 for m in ms:
  vs=[v for v in range(13) if m>>v&1]
  for ii,u in enumerate(vs):
   for v in vs[ii+1:]:covered.add((u,v))
 edges=[(u,v) for u in range(13) for v in range(u+1,13) if (u,v) not in covered]
 mo=cp_model.CpModel();bc=[mo.NewIntVar(0,6,f'b{i}') for i in range(K)];ec=[mo.NewIntVar(0,12,f'e{i}') for i in range(len(edges))]
 for i in range(K):
  for j in range(i+1,K):
   if ms[i]&ms[j]:mo.Add(bc[i]!=bc[j])
 for i,(u,v) in enumerate(edges):
  for j in range(i+1,len(edges)):
   x,y=edges[j]
   if len({u,v,x,y})<4:mo.Add(ec[i]!=ec[j])
  for z,m in enumerate(ms):
   if (m>>u&1) or (m>>v&1):mo.Add(ec[i]!=bc[z])
 t=time.time();so=cp_model.CpSolver();so.parameters.max_time_in_seconds=30;so.parameters.num_workers=1
 rr=so.Solve(mo);wt=time.time()-t
 if rr in (cp_model.OPTIMAL,cp_model.FEASIBLE):
  return dict(si=si,cand=cand,lines=ms,Cbig=7,bc=[so.Value(x) for x in bc],ec=[so.Value(x) for x in ec],time=wt)
 return dict(si=si,cand=cand,lines=ms,fail=True)

def main():
 rows=[x.strip() for x in open('/tmp/dvfec_terminal_edge_hard.txt')]
 with Pool(8) as p:out=p.map(job,rows,chunksize=1)
 with open('/tmp/dvfec_terminal_edge_hard_certs.jsonl','w') as f:
  for r in out:f.write(json.dumps(r,separators=(',',':'))+'\n')
 print('solved',sum('fail' not in r for r in out),'fail',sum('fail' in r for r in out),'of',len(out))
if __name__=='__main__':main()
