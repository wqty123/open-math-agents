# decode and independently audit row0 subsetMask=2 flat=52122 hybrid hit
lines=[]
for line in open('/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt'):
 p=line.split()
 if p[1]=='1fff':lines.append(p)
p=lines[0];masks=[int(x) for x in p[2:13]]
vv=[[v for v in range(13) if m>>v&1] for m in masks]
cov=[[False]*13 for _ in range(13)]
for tri in vv:
 for a in range(3):
  for b in range(a+1,3):
   cov[tri[a]][tri[b]]=cov[tri[b]][tri[a]]=True
cro=[]
for tri in vv:
 opts=[]
 for di,z in enumerate(tri):
  other=sorted([tri[u] for u in range(3) if u!=di])
  x,y=other
  for w in range(13):
   if w!=z and w!=x and w!=y and cov[z][w]:opts.append((z,w,x,y))
 cro.append(opts)
smask=2;flat=52122
nb=[len(cro[i]) if smask>>i&1 else 3 for i in range(11)]
choices=[];q=flat
for n in nb:choices.append(q%n);q//=n
print('nb',nb,'choices',choices,'cross choices lens',[len(x) for x in cro])
xlabel=[6,10,2,11,5,12,9,8,7,4,3,1,0]
eqs=[];colors=[]
for i,tri in enumerate(vv):
 if smask>>i&1:
  z,w,x,y=cro[i][choices[i]];kind='cross'
 else:
  di=choices[i];z=tri[di];other=sorted([tri[u] for u in range(3) if u!=di]);x,y=other;w=None;kind='loop'
 eqs.append((i,kind,x,y,z,w,tri))
 c=(xlabel[x]+xlabel[y])%13;colors.append(c)
print('eqs')
for e in eqs:
 i,kind,x,y,z,w,tri=e
 lhs=(xlabel[x]+xlabel[y])%13
 rhs=(2*xlabel[z])%13 if kind=='loop' else (xlabel[z]+xlabel[w])%13
 print(e,'lhs',lhs,'rhs',rhs,'ok',lhs==rhs,'color',lhs)
print('injective',len(set(xlabel))==13,'colors',colors,'distinct',len(set(colors)))
conf=[]
for i in range(11):
 for j in range(i+1,11):
  if masks[i]&masks[j] and colors[i]==colors[j]:conf.append((i,j,colors[i]))
print('intersecting color conflicts',conf)
print('cross shield valid',cov[eqs[1][4]][eqs[1][5]], 'z,w',eqs[1][4],eqs[1][5])
