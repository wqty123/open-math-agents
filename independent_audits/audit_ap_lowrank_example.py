# independent Python audit of row377310 orientation code242 safe-list colorability
lines=[]
for line in open('/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt'):
 p=line.split()
 if p[1]=='1fff':lines.append(p)
rowid=707425;code=3775
p=lines[rowid];masks=[int(x) for x in p[2:13]]
vv=[[v for v in range(13) if m>>v&1] for m in masks]
# build loop equations
q=code;A=[];orient=[]
for T in vv:
 d=q%3;q//=3;z=T[d];x=T[(d+1)%3];y=T[(d+2)%3]
 r=[0]*13;r[x]=1;r[y]=1;r[z]=11;A.append(r);orient.append((x,y,z))
def rref(A):
 A=[r[:] for r in A];rank=0;piv=[]
 for c in range(13):
  q0=next((r for r in range(rank,len(A)) if A[r][c]),None)
  if q0 is None:continue
  A[rank],A[q0]=A[q0],A[rank]
  iv=pow(A[rank][c],11,13);A[rank]=[(z*iv)%13 for z in A[rank]]
  for r in range(len(A)):
   if r!=rank and A[r][c]:
    f=A[r][c];A[r]=[(A[r][j]-f*A[rank][j])%13 for j in range(13)]
  piv.append(c);rank+=1
  if rank==len(A):break
 free=[c for c in range(13) if c not in piv]
 basis=[]
 for fc in free:
  x=[0]*13;x[fc]=1
  for r,c in enumerate(piv):x[c]=(-A[r][fc])%13
  basis.append(x)
 return rank,basis
rank,basis=rref(A)
lab=None
dim=len(basis)
for cd in range(1,13**dim):
 q=cd;x=[0]*13;co=[]
 for i in range(dim):co.append(q%13);q//=13
 for i,a in enumerate(co):
  if a:
   for v in range(13):x[v]=(x[v]+a*basis[i][v])%13
 if len(set(x))==13:
  lab=x;break
print('rank',rank,'dim',dim,'lab',lab,'inj',lab and len(set(lab))==13)
print('eqres',[sum(A[i][v]*lab[v] for v in range(13))%13 for i in range(11)])
# safe lists and coloring
inv={a:v for v,a in enumerate(lab)}
cov=[set() for _ in range(13)]
for T in vv:
 for x in T:
  cov[x].update(y for y in T if y!=x)
lists=[]
for T in vv:
 good=[]
 for c in range(13):
  if all((lambda pv: pv==x or pv in cov[x])(inv[(c-lab[x])%13]) for x in T):good.append(c)
 lists.append(good)
print('lists',lists)
adj=[set() for _ in range(11)]
for i in range(11):
 for j in range(i+1,11):
  if masks[i]&masks[j]:adj[i].add(j);adj[j].add(i)
assign=[None]*11
def bt():
 if all(x is not None for x in assign):return True
 opts=[]
 for i in range(11):
  if assign[i] is None:
   av=[c for c in lists[i] if all(assign[j]!=c for j in adj[i] if assign[j] is not None)]
   opts.append((len(av),i,av))
 n,i,av=min(opts)
 for c in av:
  assign[i]=c
  if bt():return True
  assign[i]=None
 return False
ok=bt()
print('colorable',ok,'assign',assign)
conf=[]
for i in range(11):
 for j in range(i+1,11):
  if masks[i]&masks[j] and assign[i]==assign[j]:conf.append((i,j))
print('conflicts',conf)
