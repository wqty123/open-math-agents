#!/usr/bin/env python3
# Generate a deterministic order10 uniform-triple geometric classification certificate.
# Self-contained except for the abstract input catalog: rows are embedded directly.
import json,lzma,hashlib,struct,sys,time
from itertools import combinations
from collections import Counter

CATFILE='/home/ubuntu/attachments/7faf05da-9bdd-41de-81bb-96f6a878c8e9/g10_exactcrit5_complements.graph6'
WITFILE='/home/ubuntu/attachments/c6ceb297-0a57-4ba1-b4d6-effd8488a651/order10_geom_positive_witnesses.json'
OUT='/home/ubuntu/order10_geom_cert.bin'
OUTXZ=OUT+'.xz'

def dec_g6(s):
    s=s.strip();n=ord(s[0])-63;a=[0]*n;z=0
    for j in range(1,n):
        for i in range(j):
            if (ord(s[1+z//6])-63)>>(5-z%6)&1:
                a[i]|=1<<j;a[j]|=1<<i
            z+=1
    return a

def pack_adj(a):
    n=len(a);out=0;bit=0
    for j in range(1,n):
        for i in range(j):
            if a[i]>>j&1:out|=1<<bit
            bit+=1
    return out

def comp_adj(h):
    n=len(h);g=[0]*n
    for i,j in combinations(range(n),2):
        if not (h[i]>>j)&1:
            g[i]|=1<<j;g[j]|=1<<i
    return g

def pack_order(order):
    x=0
    for i,v in enumerate(order):x|=v<<(4*i)
    return x

def pack_color(c):
    x=0
    for i,v in enumerate(c):x|=v<<(2*i)
    return x

def canon_color(c,order):
    mp={};out=[None]*len(c)
    for v in order:
        x=c[v]
        if x not in mp:mp[x]=len(mp)
        out[v]=mp[x]
    return out

def enum_canonical_colorings(h,order):
    n=len(h);col=[-1]*n
    def rec(z,usedcnt):
        if z==n:
            yield tuple(col)
            return
        v=order[z];forbidden=0
        for u in range(n):
            if col[u]>=0 and ((h[v]>>u)&1):forbidden|=1<<col[u]
        for c in range(min(usedcnt+1,3)):
            if not ((forbidden>>c)&1):
                col[v]=c
                yield from rec(z+1,max(usedcnt,c+1))
                col[v]=-1
    yield from rec(0,0)

def direct_data(h,color):
    n=len(h);g=comp_adj(h)
    D=sorted((i,j) for i,j in combinations(range(n),2)
             if ((g[i]>>j)&1) and color[i]!=color[j])
    groups=set()
    for e in D:groups.add(e)
    for t in combinations(range(n),3):
        if len({color[x] for x in t})==3 and all(tuple(sorted(e)) in D for e in combinations(t,2)):
            groups.add(tuple(t))
    groups=sorted(groups)
    index={gp:i for i,gp in enumerate(groups)}
    edgegroups={e:[] for e in D}
    for gi,gp in enumerate(groups):
        for e in combinations(sorted(gp),2):
            ee=tuple(sorted(e))
            if ee in edgegroups:edgegroups[ee].append(gi)
    return D,groups,index,edgegroups

def legal_options(D,groups,edgegroups,covered,mem):
    beste=None;bestopts=None
    for e in D:
        if e in covered:continue
        av=[]
        for gi in edgegroups[e]:
            gp=groups[gi]
            if any(mem[x]>=2 for x in gp):continue
            if any(tuple(sorted(x)) in covered for x in combinations(sorted(gp),2)):continue
            av.append(gi)
        if not av:return e,[],True
        if bestopts is None or len(av)<len(bestopts):
            beste=e;bestopts=av
    return beste,bestopts,False

TAG_DEAD=0;TAG_EXCESS=1;TAG_LOWEXCESS=2;TAG_BRANCH=3

def negative_tree(D,groups,edgegroups):
    mem=[0]*10;covered=set();out=bytearray();stats=Counter()
    def rec(excess):
        stats['nodes']+=1
        if excess>11:
            out.append(TAG_EXCESS);stats['excess']+=1;return False
        if len(covered)==len(D):
            if excess in (10,11):
                stats['success']+=1;return True
            out.append(TAG_LOWEXCESS);stats['lowexcess']+=1;return False
        e,opts,dead=legal_options(D,groups,edgegroups,covered,mem)
        if dead:
            out.append(TAG_DEAD);stats['dead']+=1;return False
        # canonical certificate order: ascending group index
        opts=sorted(opts)
        mask=0
        for gi in opts:mask|=1<<gi
        out.append(TAG_BRANCH);out.extend(struct.pack('<I',mask));stats['branch']+=1
        for gi in opts:
            gp=groups[gi]
            for x in gp:mem[x]+=1
            newly=[]
            for ee0 in combinations(sorted(gp),2):
                ee=tuple(sorted(ee0))
                if ee not in covered:
                    covered.add(ee);newly.append(ee)
            ok=rec(excess+len(gp)-1)
            for ee in newly:covered.remove(ee)
            for x in gp:mem[x]-=1
            if ok:return True
        return False
    ok=rec(0)
    return ok,bytes(out),stats

def validate_positive_witness(h,order,color,masks):
    n=len(h);g=comp_adj(h)
    # canonical in certificate order
    mp={}
    for v in order:
        if color[v] not in mp:mp[color[v]]=len(mp)
        if mp[color[v]]!=color[v]:return False,'color not canonical'
    # proper H coloring
    for i,j in combinations(range(n),2):
        if ((h[i]>>j)&1) and color[i]==color[j]:return False,'improper coloring'
    D=sorted((i,j) for i,j in combinations(range(n),2)
             if ((g[i]>>j)&1) and color[i]!=color[j])
    covered=[];mem=[0]*n
    for m in masks:
        vs=[x for x in range(n) if (m>>x)&1]
        if len(vs) not in (2,3):return False,'bad clique size'
        if len({color[x] for x in vs})!=len(vs):return False,'nontransverse clique'
        for a,b in combinations(vs,2):
            if not ((g[a]>>b)&1):return False,'not G clique'
            covered.append(tuple(sorted((a,b))))
        for x in vs:mem[x]+=1
    if any(x>2 for x in mem):return False,'incidence >2'
    if len(covered)!=len(set(covered)):return False,'overlap'
    if set(covered)!=set(D):return False,'direct edge mismatch'
    excess=sum(m.bit_count()-1 for m in masks)
    support=23-excess
    if excess not in (10,11) or support not in (12,13):return False,'not terminal'
    return True,(excess,support)

def main():
    catlines=[x.strip() for x in open(CATFILE) if x.strip()]
    cat=[dec_g6(s) for s in catlines]
    witjson=json.load(open(WITFILE))
    witby={w['catalogIndex']:w for w in witjson['feasible']}
    positives=sorted(witby)
    blob=bytearray(b'O10G')
    blob.extend(struct.pack('<BH',1,len(cat)))
    allstats=Counter();treesizes=[]
    for ri,(h,g6) in enumerate(zip(cat,catlines)):
        order=sorted(range(10),key=lambda x:(-h[x].bit_count(),x))
        blob.extend(struct.pack('<Q',pack_adj(h)))
        blob.extend(struct.pack('<Q',pack_order(order)))
        if ri in witby:
            w=witby[ri]
            color=canon_color(w['color'],order)
            masks=w['directCliqueMasks']
            ok,info=validate_positive_witness(h,order,color,masks)
            if not ok:raise ValueError((ri,info))
            blob.append(1)
            blob.extend(struct.pack('<I',pack_color(color)))
            blob.append(len(masks))
            for m in masks:blob.extend(struct.pack('<H',m))
            allstats['positive']+=1
        else:
            blob.append(0)
            rowstats=Counter()
            for color in enum_canonical_colorings(h,order):
                rowstats['colorings']+=1
                D,groups,index,edgegroups=direct_data(h,color)
                if len(groups)>=32:raise ValueError('group index overflow')
                ok,tree,st=negative_tree(D,groups,edgegroups)
                if ok:raise ValueError(('unexpected terminal success',ri,color))
                blob.extend(tree)
                rowstats.update(st)
            allstats.update(rowstats)
            treesizes.append((ri,len(blob)))
    xz=lzma.compress(bytes(blob),preset=9)
    open(OUT,'wb').write(blob)
    open(OUTXZ,'wb').write(xz)
    print('rows',len(cat),'positives',positives)
    print('stats',allstats)
    print('raw',len(blob),'xz',len(xz))
    print('rawsha',hashlib.sha256(blob).hexdigest())
    print('xzsha',hashlib.sha256(xz).hexdigest())
if __name__=='__main__':main()
