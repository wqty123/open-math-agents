import re,sys
lines=[]
for line in open('/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt'):
 p=line.split()
 if p[1]=='1fff':lines.append(p)

def audit(row,smask,flat,xs,colorsout):
 p=lines[row];masks=[int(z) for z in p[2:13]]
 vv=[[v for v in range(13) if m>>v&1] for m in masks]
 cov=[[False]*13 for _ in range(13)]
 for tri in vv:
  for a in range(3):
   for b in range(a+1,3):cov[tri[a]][tri[b]]=cov[tri[b]][tri[a]]=True
 cro=[]
 for tri in vv:
  opts=[]
  for di,z in enumerate(tri):
   other=sorted([tri[u] for u in range(3) if u!=di]);x,y=other
   for w in range(13):
    if w!=z and w!=x and w!=y and cov[z][w]:opts.append((z,w,x,y))
  cro.append(opts)
 nb=[len(cro[i]) if smask>>i&1 else 3 for i in range(11)]
 choices=[];q=flat
 for n in nb:choices.append(q%n);q//=n
 bad=[];eqs=[];colors=[]
 for i,tri in enumerate(vv):
  if smask>>i&1:
   z,w,x,y=cro[i][choices[i]];kind='cross'
  else:
   di=choices[i];z=tri[di];other=sorted([tri[u] for u in range(3) if u!=di]);x,y=other;w=None;kind='loop'
  lhs=(xs[x]+xs[y])%13
  rhs=(2*xs[z])%13 if kind=='loop' else (xs[z]+xs[w])%13
  if lhs!=rhs:bad.append(('eq',i,kind,x,y,z,w,lhs,rhs))
  if kind=='cross' and not cov[z][w]:bad.append(('shield',i,z,w))
  eqs.append((i,kind,x,y,z,w));colors.append(lhs)
 conf=[]
 for i in range(11):
  for j in range(i+1,11):
   if masks[i]&masks[j] and colors[i]==colors[j]:conf.append((i,j,colors[i]))
 if len(set(xs))!=13:bad.append(('noninjective',))
 if conf:bad.append(('conf',conf))
 if colorsout and colors!=colorsout:bad.append(('colorsmismatch',colors,colorsout))
 return bad,eqs,colors

text=open('/tmp/hb1_20out').read()
allbad=[];n=0
for line in text.splitlines():
 m=re.match(r'row (\d+) HIT subset (\d+) flat (\d+) rank (\d+) x((?: \d+){13}) colors((?: \d+){11})',line)
 if not m:continue
 row,smask,flat=map(int,m.group(1,2,3));xs=list(map(int,m.group(5).split()));cs=list(map(int,m.group(6).split()))
 bad,eqs,colors=audit(row,smask,flat,xs,cs);n+=1
 print('row',row,'bad',bad[:1],'subset',smask,'crossblocks',[e[0] for e in eqs if e[1]=='cross'],'colorsdistinct',len(set(colors)))
 if bad:allbad.append((row,bad))
print('audited',n,'badrows',len(allbad))
if allbad:sys.exit(1)
