# test leaf-minor ratio criterion on row0 orientation 17951, leaf block [0,10,12]
from itertools import combinations
ms=[int(x) for x in open('/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt').readline().split()[2:13]]
tri=[[v for v in range(13) if m>>v&1] for m in ms]
code=17951
mids=[];A=[]
for T in tri:
 z=T[code%3];code//=3;mids.append(z)
 aa,bb=[u for u in T if u!=z]
 row=[0]*13;row[aa]=1;row[bb]=1;row[z]=-2;A.append(row)
def detmod(M,p=13):
 n=len(M);a=[[x%p for x in r] for r in M];det=1
 for c in range(n):
  piv=next((r for r in range(c,n) if a[r][c]),None)
  if piv is None:return 0
  if piv!=c:a[c],a[piv]=a[piv],a[c];det=-det
  det=det*a[c][c]%p;iv=pow(a[c][c],p-2,p)
  for r in range(c+1,n):
   f=a[r][c]*iv%p
   for j in range(c,n):a[r][j]=(a[r][j]-f*a[c][j])%p
 return det%p
leaf=12;bi=8;a,b=0,10
red=[row for i,row in enumerate(A) if i!=bi]
# reduced columns are all except leaf; test all 10x10 minors nonzero
redmins={S:detmod([[row[c] for c in S] for row in red]) for S in combinations([v for v in range(13) if v!=leaf],10)}
print('reduced zero10minors',sum(v==0 for v in redmins.values()),'of',len(redmins))
# critical t outside a,b, compare actual full minor to expansion
for t in [v for v in range(13) if v not in {leaf,a,b}]:
 S=[v for v in range(13) if v not in {leaf,t}]
 full=detmod([[row[c] for c in S] for row in A])
 Sa=[v for v in S if v!=a];Sb=[v for v in S if v!=b]
 Ma=detmod([[row[c] for c in Sa] for row in red])
 Mb=detmod([[row[c] for c in Sb] for row in red])
 print('t',t,'full',full,'Ma Mb',Ma,Mb,'ratio',Ma*pow(Mb,-1,13)%13 if Mb else None)
