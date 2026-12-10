import itertools,os

def dec(s):
 n=ord(s[0])-63;a=[0]*n;z=0
 for j in range(1,n):
  for i in range(j):
   if (ord(s[1+z//6])-63)>>(5-z%6)&1:a[i]|=1<<j;a[j]|=1<<i
   z+=1
 return a

def enc(a,n):
 bits=[]
 for j in range(1,n):
  for i in range(j):bits.append(1 if a[i]>>j&1 else 0)
 while len(bits)%6:bits.append(0)
 out=chr(n+63)
 for k in range(0,len(bits),6):
  x=0
  for b in bits[k:k+6]:x=(x<<1)|b
  out+=chr(x+63)
 return out

def load(n,r):
 fn=f'/tmp/compcats/crit_{n}_{r}.g6'
 return [x.strip() for x in open(fn)] if os.path.exists(fn) else []

def cases(N):
 out=[]
 types=[(nn,r) for r in range(3,6) for nn in range(r,N+1)]
 for m in (1,2):
  for comb in itertools.combinations_with_replacement(types,m):
   if sum(nn-r for nn,r in comb)!=N-6:continue
   s=6-sum(r for nn,r in comb)
   if s<0 or sum(nn for nn,r in comb)+s!=N:continue
   out.append((comb,s))
 return out

for N in (8,9,10,11):
 lines=[];meta=[]
 for comb,s in cases(N):
  pools=[]
  for nn,r in comb:
   z=load(nn,r)
   if not z:break
   pools.append(z)
  else:
   for choice in itertools.product(*pools):
    a=[0]*N;off=0
    for (nn,r),g6 in zip(comb,choice):
     sub=dec(g6)
     for i in range(nn):
      for j in range(i+1,nn):
       if sub[i]>>j&1:a[off+i]|=1<<(off+j);a[off+j]|=1<<(off+i)
     off+=nn
    # remaining s vertices already isolated
    lines.append(enc(a,N));meta.append((comb,s,choice))
 open(f'/tmp/joincand{N}.g6','w').write('\n'.join(lines)+('\n' if lines else ''))
 open(f'/tmp/joincand{N}.meta','w').write('\n'.join(repr(x) for x in meta)+('\n' if meta else ''))
 print('N',N,'cases',[(x[0],x[1]) for x in cases(N)],'candidates',len(lines))
