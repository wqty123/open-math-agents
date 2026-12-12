import json,time,multiprocessing as mp
from ortools.sat.python import cp_model

def objects(rows):
    large=list(rows)
    out=list(large)
    for u in range(13):
      for v in range(u+1,13):
        p=(1<<u)|(1<<v)
        if not any((p&b)==p for b in large):out.append(p)
    return out

def solve(rec):
    rows=rec['rows'];objs=objects(rows);n=len(objs);C=13
    m=cp_model.CpModel();x=[[m.NewBoolVar(f'x{o}_{c}') for c in range(C)] for o in range(n)]
    for o in range(n):m.Add(sum(x[o])==1)
    for a in range(n):
      for b in range(a+1,n):
        if objs[a]&objs[b]:
          for c in range(C):m.Add(x[a][c]+x[b][c]<=1)
    # mild symmetry: first large row color 0 only valid if color permutation symmetry; safe because colors fully symmetric
    if n:m.Add(x[0][0]==1)
    s=cp_model.CpSolver();s.parameters.max_time_in_seconds=10;s.parameters.num_workers=1;s.parameters.log_search_progress=False
    st=s.Solve(m)
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
      colors=[next(c for c in range(C) if s.Value(x[o][c])) for o in range(n)]
      # verify
      assert all(colors[a]!=colors[b] for a in range(n) for b in range(a+1,n) if objs[a]&objs[b])
      return {'id':rec['id'],'status':'ok','colors':colors,'nobj':n,'time':s.WallTime()}
    return {'id':rec['id'],'status':str(st),'nobj':n,'time':s.WallTime()}

def work(line):return solve(json.loads(line))
if __name__=='__main__':
 lines=open('/tmp/terminal_hard319_rows.jsonl').read().splitlines()
 t=time.time()
 with mp.Pool(8) as p:res=p.map(work,lines,chunksize=1)
 ok=sum(r['status']=='ok' for r in res)
 print('solved',ok,'of',len(res),'wall',time.time()-t,'maxtime',max(r['time'] for r in res),'statuses',sorted(set(r['status'] for r in res)))
 with open('/tmp/terminal_hard319_exact_colors.jsonl','w') as f:
  for r in res:f.write(json.dumps(r,separators=(',',':'))+'\n')
 print('nobj range',min(r['nobj'] for r in res),max(r['nobj'] for r in res))
 print('failed',[r['id'] for r in res if r['status']!='ok'][:20])
