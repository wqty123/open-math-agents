# independent audit of row0 base orientation 17951 two-cross alterations
lines=[]
for line in open('/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt'):
    p=line.split()
    if p[1]=='1fff': lines.append(p)
p=lines[0]; masks=[int(x) for x in p[2:13]]
vv=[[v for v in range(13) if m>>v&1] for m in masks]
cov=[[False]*13 for _ in range(13)]
for tri in vv:
    for a in range(3):
        for b in range(a+1,3):
            x,y=tri[a],tri[b];cov[x][y]=cov[y][x]=True
def rref(A):
    A=[r[:] for r in A];rank=0;piv=[]
    for c in range(13):
        q=next((r for r in range(rank,len(A)) if A[r][c]),None)
        if q is None:continue
        A[rank],A[q]=A[q],A[rank]
        iv=pow(A[rank][c],11,13)
        A[rank]=[(x*iv)%13 for x in A[rank]]
        for r in range(len(A)):
            if r!=rank and A[r][c]:
                f=A[r][c]
                A[r]=[(A[r][j]-f*A[rank][j])%13 for j in range(13)]
        piv.append(c);rank+=1
        if rank==len(A):break
    free=[c for c in range(13) if c not in piv]
    basis=[]
    for fc in free:
        x=[0]*13;x[fc]=1
        for r,c in enumerate(piv):x[c]=(-A[r][fc])%13
        basis.append(x)
    return rank,basis
q=17951;A0=[];xx=[];yy=[];ap=[]
for tri in vv:
    d=q%3;q//=3;z=tri[d];x=tri[(d+1)%3];y=tri[(d+2)%3]
    row=[0]*13;row[x]=1;row[y]=1;row[z]=11
    A0.append(row);xx.append(x);yy.append(y);ap.append(z)
rank,basis=rref(A0)
print('base rank',rank,'inj basis',[len(set(x))==13 for x in basis])
tot=inj=proper=0;rankhist={};injdetails=[]
for cb1 in range(11):
  for cb2 in range(cb1+1,11):
    ns1=[w for w in range(13) if w!=ap[cb1] and w!=xx[cb1] and w!=yy[cb1] and cov[ap[cb1]][w]]
    ns2=[w for w in range(13) if w!=ap[cb2] and w!=xx[cb2] and w!=yy[cb2] and cov[ap[cb2]][w]]
    for w1 in ns1:
      for w2 in ns2:
        A=[r[:] for r in A0]
        A[cb1][ap[cb1]]=12;A[cb1][w1]=12
        A[cb2][ap[cb2]]=12;A[cb2][w2]=12
        rank,basis=rref(A);tot+=1;rankhist[rank]=rankhist.get(rank,0)+1
        # enumerate nullspace because dimension may >2, first 3 basis vectors enough for dim<=3 combinations
        dim=len(basis);found=None
        for code in range(1,13**dim):
          q=code;x=[0]*13
          for i in range(dim):
            co=q%13;q//=13
            if co:
              x=[(x[v]+co*basis[i][v])%13 for v in range(13)]
          if len(set(x))==13:found=x;break
        if found:
          inj+=1;cols=[(found[xx[i]]+found[yy[i]])%13 for i in range(11)]
          conf=sum(1 for i in range(11) for j in range(i+1,11) if masks[i]&masks[j] and cols[i]==cols[j])
          injdetails.append((cb1,cb2,w1,w2,rank,conf,found,cols))
          if conf==0:proper+=1
print('tot',tot,'inj',inj,'proper',proper,'rankhist',rankhist,'firstinj',injdetails[:2])
