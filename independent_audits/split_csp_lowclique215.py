#!/usr/bin/env python3
"""Experimental split-coloring CSP certificates for the 215 support-12 rows in
Lowclique355RoundRobinCertificates.lean.  This is an audit/experiment artifact, not yet a
kernel-checked proof artifact."""
import json,re,time

SRC='/home/ubuntu/repos/oma-r2h2/.oma/formal-conjectures/Lowclique355RoundRobinCertificates.lean'

def pos(w,i): return (w>>(5*i))%32

def apply_perm_mask(w,b):
    out=0
    for i in range(13):
        if (b>>i)&1: out |= 1<<pos(w,i)
    return out

def rot_mask(b,m):
    out=0
    for x in range(13):
        if (b>>x)&1: out |= 1<<((x-m)%13)
    return out

def elems(b): return [x for x in range(13) if (b>>x)&1]
def pop(b): return bin(b).count('1')

def parse_rows():
    s=open(SRC).read()
    start=s.index('def lowclique355Rows'); end=s.index('def lowclique355AllTermOK')
    rows=[]
    for m in re.finditer(r'\((\d+),\s*\[([^\]]*)\],\s*(\d+)\)',s[start:end]):
        rows.append((int(m.group(1)),[int(x) for x in m.group(2).split(',') if x.strip()],int(m.group(3))))
    return rows

def rotate_perm(k):
    base=list(range(1,13))
    im=base[k:]+base[:k]
    return {x:im[x-1] for x in range(1,13)}

def remap_mask(b,perm):
    out=0
    for x in range(1,13):
        if (b>>x)&1: out |= 1<<perm[x]
    return out

def support12_data(row,k):
    w,bs,_=row
    rb=[apply_perm_mask(w,b) for b in bs]
    sup=0
    for b in rb: sup|=b
    if pop(sup)!=12: return None
    miss=next(x for x in range(13) if not ((sup>>x)&1))
    rr=[rot_mask(b,miss) for b in rb]
    perm=rotate_perm(k)
    rr=[remap_mask(b,perm) for b in rr]
    lines=list(rr)
    for x in range(1,13):
        for y in range(x+1,13):
            q=(1<<x)|(1<<y)
            if all((q&b)!=q for b in rr): lines.append(q)
    domains=[]
    for b in lines:
        xs=elems(b)
        domains.append(set(range(0,min(xs)))|set(range(max(xs),12)))
    adj=[set() for _ in lines]
    for i in range(len(lines)):
        for j in range(i+1,len(lines)):
            if lines[i]&lines[j]: adj[i].add(j); adj[j].add(i)
    # ordered original post-w vertices, inverse of residue->abstract position permutation
    order=[]
    for p in range(1,13):
        r=next(r for r in range(1,13) if perm[r]==p)
        v=(r+miss)%13
        order.append(v)
    return miss,lines,domains,adj,order

def solve(data,timelimit=2):
    _,lines,domains,adj,_=data; n=len(lines); start=time.time(); ass=[None]*n
    def bt():
        if time.time()-start>timelimit: raise TimeoutError
        best=-1; bestopts=None
        for i in range(n):
            if ass[i] is None:
                used={ass[j] for j in adj[i] if ass[j] is not None}
                opts=domains[i]-used
                if not opts: return False
                if bestopts is None or len(opts)<len(bestopts) or (len(opts)==len(bestopts) and len(adj[i])>len(adj[best])):
                    best=i; bestopts=opts
        if best<0: return True
        i=best
        def lcv(c): return sum(c in domains[j] and ass[j] is None for j in adj[i])
        for c in sorted(bestopts,key=lcv):
            ass[i]=c
            ok=True
            for j in adj[i]:
                if ass[j] is None:
                    used={ass[k] for k in adj[j] if ass[k] is not None}
                    if not (domains[j]-used): ok=False; break
            if ok and bt(): return True
            ass[i]=None
        return False
    try:
        return ass[:] if bt() else False
    except TimeoutError:
        return 'timeout'

def verify(data,ass):
    _,lines,domains,adj,_=data
    for i,(b,c) in enumerate(zip(lines,ass)):
        xs=elems(b)
        if c not in domains[i] or not (all(x<=c for x in xs) or all(c<x for x in xs)): return False
    for i in range(len(lines)):
        for j in adj[i]:
            if j>i and ass[i]==ass[j]: return False
    return True

def main():
    rows=parse_rows(); certs=[]; failures=[]
    for idx,row in enumerate(rows):
        done=False
        for k in range(12):
            data=support12_data(row,k)
            if data is None: break
            ass=solve(data)
            if ass not in (False,'timeout') and verify(data,ass):
                certs.append({'row':idx,'rotation':k,'order':data[4],'assignment':ass})
                done=True; break
        if not done and support12_data(row,0) is not None: failures.append(idx)
    print(json.dumps({'rows':len(rows),'support12_certified':len(certs),'failures':failures},sort_keys=True))
    with open('/tmp/r2h2handoff/independent_audits/lowclique215_split_certificate_experiment.jsonl','w') as f:
        for c in certs: f.write(json.dumps(c,separators=(',',':'))+'\n')

if __name__=='__main__': main()
