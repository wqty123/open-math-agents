# Self-contained SF-DEL1 generator/validator.
# Input: critical_filter_cert.bin in the same directory (or /home/ubuntu).
import struct,json,hashlib,os
from itertools import combinations
from collections import defaultdict,Counter

def load_rows(path):
    raw=open(path,'rb').read();p=8;rows=[]
    for z in range(int.from_bytes(raw[4:8],'little')):
        d=raw[p];p+=1;ms=[]
        for i in range(d):ms.append(int.from_bytes(raw[p:p+2],'little'));p+=2
        p+=d*(d-1);rows.append(ms)
    return rows

def adjG(ms):
    n=len(ms);a=[0]*n
    for i in range(n):
        for j in range(i+1,n):
            if ms[i]&ms[j]:a[i]|=1<<j;a[j]|=1<<i
    return a

def compH(a):
    n=len(a);h=[0]*n
    for i in range(n):
        for j in range(i+1,n):
            if not a[i]>>j&1:h[i]|=1<<j;h[j]|=1<<i
    return h

def comps(h):
    n=len(h);seen=0;out=[]
    for s in range(n):
        if seen>>s&1:continue
        cur=1<<s
        while True:
            add=0
            for i in range(n):
                if cur>>i&1:add|=h[i]
            new=cur|add
            if new==cur:break
            cur=new
        seen|=cur;out.append([i for i in range(n) if cur>>i&1])
    return out

def induced(g,c):
    mp={v:i for i,v in enumerate(c)};n=len(c);a=[0]*n
    for x in c:
        for y in c:
            if x<y and g[x]>>y&1:a[mp[x]]|=1<<mp[y];a[mp[y]]|=1<<mp[x]
    return a

def iso(a,b):
    n=len(a)
    if n!=len(b) or sorted(x.bit_count() for x in a)!=sorted(x.bit_count() for x in b):return False
    mp={};used=set();order=sorted(range(n),key=lambda x:-a[x].bit_count())
    def rec(z):
        if z==n:return True
        x=order[z]
        for y in range(n):
            if y in used or b[y].bit_count()!=a[x].bit_count():continue
            if any(bool(a[x]>>u&1)!=bool(b[y]>>v&1) for u,v in mp.items()):continue
            mp[x]=y;used.add(y)
            if rec(z+1):return True
            del mp[x];used.remove(y)
        return False
    return rec(0)

def colorable(g,k):
    n=len(g);order=sorted(range(n),key=lambda x:-g[x].bit_count());col=[-1]*n
    def rec(z):
        if z==n:return True
        v=order[z];used=0
        for u in range(n):
            if col[u]>=0 and g[v]>>u&1:used|=1<<col[u]
        for c in range(k):
            if not used>>c&1:
                col[v]=c
                if rec(z+1):return True
                col[v]=-1
        return False
    return rec(0)

def chrom(g):
    for k in range(1,len(g)+1):
        if colorable(g,k):return k
    raise AssertionError

def clique_mask(h,vs):
    return all(h[a]>>b&1 for a,b in combinations(list(vs),2))

def perfect_matching(h,verts):
    verts=set(verts)
    if not verts:return []
    a=min(verts)
    for b in sorted(verts-{a}):
        if not (h[a]>>b&1):continue
        out=perfect_matching(h,verts-{a,b})
        if out is not None:return [(1<<a)|(1<<b)]+out
    return None

def find_partition(h,n,k,v):
    verts={x for x in range(n) if x!=v};need=k-1
    if n%2:return perfect_matching(h,verts)
    for tri in combinations(sorted(verts),3):
        if not clique_mask(h,tri):continue
        mm=perfect_matching(h,verts-set(tri))
        if mm is not None and len(mm)==need-1:return [sum(1<<x for x in tri)]+mm
    return None

def adjbits(g):
    n=len(g);bits=[]
    for j in range(1,n):
        for i in range(j):bits.append((g[i]>>j)&1)
    out=bytearray((len(bits)+7)//8)
    for z,b in enumerate(bits):
        if b:out[z//8]|=1<<(z%8)
    return bytes(out)

def masks_bytes(ms,n):
    return b''.join(m.to_bytes((n+7)//8,'little') for m in ms)

def generate(cert_path,out_path):
    rowsin=load_rows(cert_path);factors=defaultdict(list)
    for ms in rowsin:
        gg=adjG(ms);hh=compH(gg)
        for c in comps(hh):
            if len(c)==1 or len(c)>10:continue
            a=induced(gg,c);k=chrom(a)
            factors[(len(c),k)].append(a)
    rows=[]
    for key,ls in sorted(factors.items()):
        if key not in {(5,3),(7,4),(8,4),(9,5),(10,5)}:continue
        reps=[]
        for a in ls:
            if not any(iso(a,r) for r in reps):reps.append(a)
        n,k=key
        for idx,g in enumerate(reps):
            h=compH(g);wit=[]
            for v in range(n):
                w=find_partition(h,n,k,v)
                if w is None:raise RuntimeError(f'no witness n{n} row{idx} del{v}')
                wit.append(w)
            rows.append((n,k,g,wit))
    out=bytearray(b'SFD1'+bytes([1])+struct.pack('<I',len(rows)))
    for n,k,g,wit in rows:
        out+=bytes([n,k])+adjbits(compH(g))
        for w in wit:out+=masks_bytes(w,n)
    open(out_path,'wb').write(out)
    return rows,bytes(out)

def validate(raw):
    assert raw[:4]==b'SFD1';cnt=struct.unpack('<I',raw[5:9])[0];p=9;bad=[];summary=[]
    for ri in range(cnt):
        n,k=raw[p],raw[p+1];p+=2
        abits=raw[p:p+(n*(n-1)//2+7)//8];p+=(n*(n-1)//2+7)//8
        h=[0]*n;z=0
        for j in range(1,n):
            for i in range(j):
                if abits[z//8]>>(z%8)&1:h[i]|=1<<j;h[j]|=1<<i
                z+=1
        nb=(n+7)//8
        for v in range(n):
            ms=[]
            for q in range(k-1):ms.append(int.from_bytes(raw[p:p+nb],'little'));p+=nb
            full=0;ok=True
            for m in ms:
                if m&full or m>>v&1 or m.bit_count()<2:ok=False
                vs=[x for x in range(n) if m>>x&1]
                if not all(h[a]>>b&1 for a,b in combinations(vs,2)):ok=False
                full|=m
            if full!=sum(1<<x for x in range(n) if x!=v):ok=False
            if not ok:bad.append((ri,n,k,v))
        summary.append((n,k))
    if p!=len(raw):raise ValueError('trailing bytes')
    return bad,summary

if __name__=='__main__':
    cert='/home/ubuntu/critical_filter_cert.bin'
    if not os.path.exists(cert):cert='critical_filter_cert.bin'
    rows,raw=generate(cert,'/home/ubuntu/sfdel1_small_factors.bin')
    bad,summary=validate(raw)
    sha=hashlib.sha256(raw).hexdigest();ctr=Counter(summary)
    print('rows',len(rows),'bad',len(bad),'bytes',len(raw),'sha256',sha)
    print('by n,k',ctr)
    open('/home/ubuntu/sfdel1_small_factors_summary.json','w').write(json.dumps({'rows':len(rows),'bad':len(bad),'bytes':len(raw),'sha256':sha,'by_nk':{str(k):v for k,v in ctr.items()}},indent=2))
    if bad:raise SystemExit(1)
