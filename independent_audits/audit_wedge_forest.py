# audit wedge-matrix Cauchy-Binet/forest expansion for selected orientations
from itertools import combinations
from collections import Counter

def det_bareiss(M):
 a=[r[:] for r in M];n=len(a);sign=1
 for k in range(n-1):
  piv=None
  for i in range(k,n):
   if a[i][k]:piv=i;break
  if piv is None:return 0
  if piv!=k:a[k],a[piv]=a[piv],a[k];sign=-sign
  for i in range(k+1,n):
   for j in range(k+1,n):a[i][j]=(a[i][j]*a[k][k]-a[i][k]*a[k][j])//(a[k-1][k-1] if k else 1)
  for i in range(k+1,n):a[i][k]=0
 return sign*a[n-1][n-1]

def build(ms,code):
 tri=[[v for v in range(13) if m>>v&1] for m in ms];mids=[];he=[]
 for T in tri:
  z=T[code%3];code//=3;mids.append(z)
  a,b=[v for v in T if v!=z];he.append([(z,a),(z,b)])
 A=[]
 for T,z in zip(tri,mids):
  a,b=[v for v in T if v!=z]
  row=[0]*13;row[a]+=1;row[b]+=1;row[z]-=2;A.append(row)
 return tri,mids,he,A

def forest_status(edges,r,s):
 par=list(range(13))
 def find(x):
  while par[x]!=x:par[x]=par[par[x]];x=par[x]
  return x
 cyc=False
 for a,b in edges:
  aa,bb=find(a),find(b)
  if aa==bb:cyc=True
  else:par[aa]=bb
 comps=len({find(v) for v in range(13)})
 return (not cyc) and comps==2 and find(r)!=find(s)

def signed_terms(he,r,s):
 pos=neg=valid=0
 for bits in range(2**11):
  edges=[he[i][bits>>i&1] for i in range(11)]
  if forest_status(edges,r,s):
   valid+=1
   # signs require incidence determinant; compute directly
   # omitted for aggregate in this helper
 return valid

def cauchy_signed_sum(he,r,s):
 # build halfedge incidence rows and exact CB sum
 N=[]
 for opts in he:
  for z,v in opts:
   row=[0]*13;row[v]+=1;row[z]-=1;N.append(row)
 M=[]
 for i in range(11):
  row=[0]*22;row[2*i]=1;row[2*i+1]=1;M.append(row)
 cols=[c for c in range(13) if c not in (r,s)]
 tot=pos=neg=valid=0
 for bits in range(2**11):
  sel=[2*i+(bits>>i&1) for i in range(11)]
  dm=det_bareiss([[M[i][k] for k in sel] for i in range(11)])
  dn=det_bareiss([[N[k][c] for c in cols] for k in sel])
  val=dm*dn
  if val:
   valid+=1;tot+=val
   if val>0:pos+=1
   else:neg+=1
 return tot,pos,neg,valid

def minor_det(A,r,s):
 cols=[c for c in range(13) if c not in (r,s)]
 return det_bareiss([[row[c] for c in cols] for row in A])

row0=[int(x) for x in open('/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt').readline().split()[2:13]]
ex1=[7,25,98,392,1568,2177,2320,577,5121,4132,2068]
examples=[('row0valid',row0,17951,(0,1)),('ex1rank11',ex1,1,(0,1)),('ex1rank11',ex1,1,(0,2)),('ex1rank11',ex1,1,(1,2))]
for name,ms,code,pair in examples:
 tri,mids,he,A=build(ms,code)
 D=minor_det(A,*pair);tot,pos,neg,valid=cauchy_signed_sum(he,*pair)
 print(name,'pair',pair,'minor',D,'cauchy',tot,'pos',pos,'neg',neg,'valid',valid,'match',D==tot)
