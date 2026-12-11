#!/usr/bin/env python3
# Direct positive-certificate search for exact-five proper completion colorings.
# A MILP feasible point is sound by construction; solver failure proves nothing.
import argparse,gzip,json,sys
import numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds

def verts(m):return [i for i in range(13) if m>>i&1]
def complement(ms):
 cov=set()
 for m in ms:
  A=verts(m)
  for ii,u in enumerate(A):
   for v in A[ii+1:]:cov.add((u,v))
 return [(i,j) for j in range(13) for i in range(j) if (i,j) not in cov]
def lines_for(row):
 ms=list(map(int,row.split()[2:]));pes=complement(ms)
 return ms,pes,[verts(m) for m in ms]+[[u,v] for u,v in pes]
def solve(row,time_limit=10):
 ms,pes,lines=lines_for(row)
 var=[];idx={}
 for li,A in enumerate(lines):
  cs=range(5) if li<len(ms) else range(13)
  for c in cs:idx[(li,c)]=len(var);var.append((li,c))
 nvar=len(var);cons=[];lb=[];ub=[]
 for li in range(len(lines)):
  a=np.zeros(nvar)
  cs=range(5) if li<len(ms) else range(13)
  for c in cs:a[idx[(li,c)]]=1
  cons.append(a);lb.append(1);ub.append(1)
 for v in range(13):
  for c in range(13):
   a=np.zeros(nvar)
   for li,A in enumerate(lines):
    if v in A and (li,c) in idx:a[idx[(li,c)]]=1
   if a.any():cons.append(a);lb.append(0);ub.append(1)
 res=milp(np.zeros(nvar),integrality=np.ones(nvar),bounds=Bounds(0,1),constraints=LinearConstraint(np.array(cons),lb,ub),options={'time_limit':time_limit})
 if not res.success:return None,res.message
 cols=[]
 for li in range(len(lines)):
  got=[c for (lj,c),k in idx.items() if lj==li and res.x[k]>.5]
  cols.append(got[0] if len(got)==1 else -1)
 return cols,'ok'
def verify(row,cols):
 ms,pes,lines=lines_for(row)
 if len(cols)!=len(lines) or any(c<0 for c in cols):return False
 if any(c>=5 for c in cols[:len(ms)]):return False
 for i,A in enumerate(lines):
  for j in range(i+1,len(lines)):
   if cols[i]==cols[j] and set(A)&set(lines[j]):return False
 return True
def record(row,cols):
 ms,pes,lines=lines_for(row);hx='0123456789abc'
 return {'row':row,'c':''.join(str(x) for x in cols[:len(ms)]),'p':''.join(hx[x] for x in cols[len(ms):])}
def inp(path):
 return gzip.open(path,'rt') if path.endswith('.gz') else open(path)
def main():
 ap=argparse.ArgumentParser();ap.add_argument('rows');ap.add_argument('out');ap.add_argument('--time-limit',type=float,default=10);a=ap.parse_args()
 outs=[]
 with inp(a.rows) as f:
  for line in f:
   line=line.strip()
   if not line:continue
   if line.startswith('{'): row=json.loads(line)['row']
   else: row=line
   cols,msg=solve(row,a.time_limit)
   if cols is None or not verify(row,cols):
    outs.append({'row':row,'error':'direct_milp_no_certificate','message':msg})
   else:outs.append(record(row,cols))
 with open(a.out,'w') as f:
  for x in outs:f.write(json.dumps(x,separators=(',',':'))+'\n')
 print('wrote',len(outs),'ok',sum('error' not in x for x in outs),'fail',sum('error' in x for x in outs))
if __name__=='__main__':main()
