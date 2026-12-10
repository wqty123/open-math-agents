from itertools import combinations
from functools import lru_cache
from collections import Counter

def readhex(line):
    a=[int(x,16) for x in line.split()]
    return a

def has_cover(a,need):
    n=len(a);full=(1<<n)-1
    cliques=[]
    # maximal not needed: any clique mask up to n; n=9 =>511
    for mask in range(1,1<<n):
        vs=[i for i in range(n) if mask>>i&1]
        ok=True
        for ii,x in enumerate(vs):
            for y in vs[ii+1:]:
                if not (a[x]>>y)&1:ok=False;break
            if not ok:break
        if ok:cliques.append(mask)
    @lru_cache(None)
    def rec(rem,parts):
        if not rem:return parts==0
        if parts==0:return False
        x=(rem&-rem).bit_length()-1
        # clique sizes bounded only by n; choose larger first implicitly irrelevant
        for c in cliques:
            if (c>>x)&1 and not (c&~rem) and rec(rem&~c,parts-1):return True
        return False
    return rec(full,need)

def pm(a,rem):
    if not rem:return True
    x=(rem&-rem).bit_length()-1;rr=rem&~(1<<x);bits=a[x]&rr
    while bits:
        y=(bits&-bits).bit_length()-1
        if pm(a,rr&~(1<<y)):return True
        bits&=bits-1
    return False

def induced(a,keep):
    inds=[u for u in range(len(a)) if keep>>u&1];pos={u:i for i,u in enumerate(inds)};aa=[0]*len(inds)
    for i,u in enumerate(inds):
        for j,v in enumerate(inds):
            if (a[u]>>v)&1:aa[i]|=1<<j
    return aa

rows=[]
tridist=Counter();edged=Counter();fcbad=0
for line in open('/tmp/fc9.hex'):
    a=readhex(line);n=9;full=(1<<n)-1
    # independent factorcritical validation
    okfc=True
    for v in range(n):
        aa=induced(a,full&~(1<<v))
        if not pm(aa,(1<<(n-1))-1):okfc=False;break
    if not okfc:fcbad+=1;continue
    if not has_cover(a,4):
        rows.append(a)
        tri=sum(((a[i]&a[j]).bit_count() for i in range(n) for j in range(i+1,n) if (a[i]>>j)&1))//3
        tridist[tri]+=1;edged[sum(x.bit_count() for x in a)//2]+=1
print('input4717 fcbad',fcbad,'exact5 candidates',len(rows),'tridist',sorted(tridist.items()),'edgedist',sorted(edged.items()))
# output canonical-ish hex rows
with open('/tmp/g9_exact5_generated.hex','w') as f:
    for a in rows:f.write(' '.join(hex(x) for x in a)+'\n')
