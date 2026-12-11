# analyze leaf safe-color structure for row0 known orientation 17951
from itertools import combinations
ms=[int(x) for x in open('/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt').readline().split()[2:13]]
tri=[[v for v in range(13) if m>>v&1] for m in ms]
code=17951
# build equations
A=[];mids=[]
for T in tri:
 z=T[code%3];code//=3;mids.append(z)
 a,b=[v for v in T if v!=z]
 row=[0]*13;row[a]=1;row[b]=1;row[z]=-2;A.append(row)
# modular RREF and nullspace basis
M=[r[:] for r in A];R=0;piv=[]
for c in range(13):
 p=next((r for r in range(R,11) if M[r][c]%13),None)
 if p is None:continue
 M[R],M[p]=M[p],M[R];iv=pow(M[R][c]%13,-1,13)
 for j in range(13):M[R][j]=M[R][j]*iv%13
 for r in range(11):
  if r!=R and M[r][c]%13:
   f=M[r][c]%13
   for j in range(13):M[r][j]=(M[r][j]-f*M[R][j])%13
 piv.append(c);R+=1
free=[c for c in range(13) if c not in piv]
basis=[]
for fc in free:
 x=[0]*13;x[fc]=1
 for r,pc in enumerate(piv):x[pc]=(-M[r][fc])%13
 basis.append(x)
print('rank',R,'free',free,'basis',basis)
# find injective
inj=None
for c0 in range(13):
 for c1 in range(13):
  x=[(c0*basis[0][v]+c1*basis[1][v])%13 for v in range(13)]
  if len(set(x))==13:inj=x;break
 if inj:break
print('inj',inj,'mids',mids)
# safe lists generalized
inv={a:v for v,a in enumerate(inj)}
cov=[set() for _ in range(13)]
for T in tri:
 for a in T:
  for b in T:
   if a!=b:cov[a].add(b)
lists=[]
for T in tri:
 ls=[]
 for c in range(13):
  ok=True
  for v in T:
   pv=inv[(c-inj[v])%13]
   if pv!=v and pv not in cov[v]:ok=False;break
  if ok:ls.append(c)
 lists.append(ls)
print('lists',lists)
# greedy/backtrack proper coloring and output one
assign=[None]*11
def bt():
 if all(a is not None for a in assign):return True
 best=None;opts=None
 for i in range(11):
  if assign[i] is not None:continue
  oo=[]
  for c in lists[i]:
   if all(assign[j] is None or not(set(tri[i])&set(tri[j])) or assign[j]!=c for j in range(11)):oo.append(c)
  if opts is None or len(oo)<len(opts):best,opts=i,oo
 if not opts:return False
 for c in opts:
  assign[best]=c
  if bt():return True
 assign[best]=None;return False
print('colorable',bt(),'assign',assign)
# leaf vertex 12, its block
leaf=12;bi=[i for i,T in enumerate(tri) if leaf in T][0];a,b=[v for v in tri[bi] if v!=leaf]
V,A0,B0=inj[leaf],inj[a],inj[b]
print('leafblock',bi,tri[bi],'endpoints',a,b,'labels VAB',V,A0,B0,'targetcolors',2*V%13,(V+A0)%13,(V+B0)%13,'blocksafe',lists[bi],'assigned',assign[bi])
print('neighbors',[(i,tri[i],assign[i]) for i in range(11) if i!=bi and set(tri[i])&set(tri[bi])])
print('leaf target labels',[7*(A0+B0)%13,(2*A0-B0)%13,(2*B0-A0)%13], 'actual',V)
