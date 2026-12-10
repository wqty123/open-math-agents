#!/usr/bin/env python3
"""Experimental split-coloring CSP audit for all 9,319 support-12 exact terminal rows in the
packaged highclique proofcert.  Parses the compressed TermC*T12 data directly.  Not a kernel proof."""
import os,re,sys,time,json
sys.set_int_max_str_digits(300000)
ROOT='/tmp/hcproof/E19m'  # extraction of highclique_proofcert_full.tar.gz

def pop(b): return bin(b).count('1')
def elems(b): return [x for x in range(13) if (b>>x)&1]
def pos(w,i): return (w>>(5*i))%32
def apply_mask(w,b):
    out=0
    for i in range(13):
        if (b>>i)&1: out|=1<<pos(w,i)
    return out
def rot_mask(b,m):
    out=0
    for x in range(13):
        if (b>>x)&1: out|=1<<((x-m)%13)
    return out
def perm_mask(b,perm):
    out=0
    for x in range(1,13):
        if (b>>x)&1: out|=1<<perm[x]
    return out
def rotate_perm(k):
    base=list(range(1,13)); im=base[k:]+base[:k]
    return {x:im[x-1] for x in range(1,13)}
PERMS=[rotate_perm(k) for k in range(12)]

def parse_nat(s,name): return int(re.search(r'def '+name+r' : Nat := (\d+)',s).group(1))
def parse_list(s,name):
    m=re.search(r'def '+name+r' : List Nat := \[([^\]]*)\]',s)
    return [int(x) for x in m.group(1).split(',') if x.strip()]
def bits(x,p,l): return (x>>p)&((1<<l)-1)
def load_pair(c,t):
    s=open(f'{ROOT}/TermC{c}T{t}/Data.lean').read()
    cs=open(f'{ROOT}/CertC{c}T{t}/Data.lean').read()
    return {'nodeBits':parse_nat(s,'nodeBits'),'candBits':parse_nat(s,'candBits'),
            'termBits':parse_nat(s,'termBits'),'nodeCount':parse_nat(s,'nodeCount'),
            'core':parse_list(cs,'CORE')}
def ext_of_node(D,i):
    e=bits(D['nodeBits'],i*64,64); k=bits(e,0,3)
    return [bits(e,3+10*j,10) for j in range(k)]
def row_data(D,i):
    blocks=D['core']+[bits(D['candBits'],a*16,16) for a in ext_of_node(D,i)]
    sup=0
    for b in blocks: sup|=b
    if pop(sup)!=12: return None
    e=bits(D['termBits'],i*128,128)
    if not (e&1): return None
    return blocks,(e>>1)&((1<<65)-1)
def build_csp(blocks,w,perm):
    rb=[apply_mask(w,b) for b in blocks]
    sup=0
    for b in rb: sup|=b
    miss=next(x for x in range(13) if not ((sup>>x)&1))
    rr=[perm_mask(rot_mask(b,miss),perm) for b in rb]
    lines=list(rr)
    for x in range(1,13):
        for y in range(x+1,13):
            q=(1<<x)|(1<<y)
            if all((q&b)!=q for b in rr): lines.append(q)
    domains=[]; adj=[set() for _ in lines]
    for b in lines:
        xs=elems(b); domains.append(set(range(0,min(xs)))|set(range(max(xs),12)))
    for i in range(len(lines)):
        for j in range(i+1,len(lines)):
            if lines[i]&lines[j]: adj[i].add(j); adj[j].add(i)
    return lines,domains,adj
def solve_csp(data,timelimit=1):
    lines,domains,adj=data; n=len(lines); start=time.time(); ass=[None]*n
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
        for c in sorted(bestopts):
            ass[i]=c
            ok=True
            for j in adj[i]:
                if ass[j] is None:
                    used={ass[k] for k in adj[j] if ass[k] is not None}
                    if not (domains[j]-used): ok=False; break
            if ok and bt(): return True
            ass[i]=None
        return False
    try: return ass[:] if bt() else False
    except TimeoutError: return 'timeout'
def verify(data,ass):
    lines,domains,adj=data
    for i,(b,c) in enumerate(zip(lines,ass)):
        xs=elems(b)
        if c not in domains[i] or not (all(x<=c for x in xs) or all(c<x for x in xs)): return False
    for i in range(len(lines)):
        for j in adj[i]:
            if j>i and ass[i]==ass[j]: return False
    return True


def order_for(miss,perm):
    order=[]
    for p in range(1,13):
        r=next(r for r in range(1,13) if perm[r]==p)
        order.append((r+miss)%13)
    return order

def shift_down(b):
    out=0
    for x in range(1,13):
        if (b>>x)&1: out|=1<<(x-1)
    return out

def target_pair_order(big):
    lines=[]
    for j in range(12):
        for i in range(j):
            q=(1<<i)|(1<<j)
            if all(bin(q&b).count('1')<=1 for b in big): lines.append(q)
    return lines

def convert_assignment(blocks,w,perm,ass):
    rb=[apply_mask(w,b) for b in blocks]
    sup=0
    for b in rb: sup|=b
    miss=next(x for x in range(13) if not ((sup>>x)&1))
    rr=[perm_mask(rot_mask(b,miss),perm) for b in rb]
    orig=list(rr)
    for x in range(1,13):
        for y in range(x+1,13):
            q=(1<<x)|(1<<y)
            if all((q&b)!=q for b in rr): orig.append(q)
    big=[shift_down(b) for b in rr]
    mp={shift_down(b):i for i,b in enumerate(orig)}
    ps=target_pair_order(big)
    lines=big+ps
    try: outass=[ass[mp[q]] for q in lines]
    except KeyError: return None
    return order_for(miss,perm),rb,big,outass

def emit_main():
    totals={'exact':0,'solved':0,'emitted':0,'fail':0}
    with open('/home/ubuntu/highclique9319_rowcertificates.jsonl','w') as out:
      for c in [0,1,2,3,4,5,6,7,8,9,10,11,12,14]:
        D=load_pair(c,12)
        for i in range(D['nodeCount']):
            rd=row_data(D,i)
            if rd is None: continue
            totals['exact']+=1; blocks,w=rd; done=False
            for k,perm in enumerate(PERMS):
                data=build_csp(blocks,w,perm); ans=solve_csp(data)
                if ans not in (False,'timeout') and verify(data,ans):
                    totals['solved']+=1
                    conv=convert_assignment(blocks,w,perm,ans)
                    if conv is not None:
                        order,tb,big,outass=conv
                        out.write(json.dumps({'chunk':c,'node':i,'rotation':k,'order':order,'targetBlocks':tb,'certBlocks':big,'colors':outass},separators=(',',':'))+'\n')
                        totals['emitted']+=1
                    done=True; break
            totals['fail']+=not done
    print(totals)

def main():
    totals={'exact':0,'solved':0,'fail':0}; rot_total={}; details={}
    for c in [0,1,2,3,4,5,6,7,8,9,10,11,12,14]:
        D=load_pair(c,12); counts={'exact':0,'solved':0,'fail':0}; rots={}
        for i in range(D['nodeCount']):
            rd=row_data(D,i)
            if rd is None: continue
            counts['exact']+=1; blocks,w=rd; ok=False
            for k,perm in enumerate(PERMS):
                data=build_csp(blocks,w,perm); ans=solve_csp(data)
                if ans not in (False,'timeout') and verify(data,ans):
                    ok=True; rots[k]=rots.get(k,0)+1; rot_total[k]=rot_total.get(k,0)+1; break
            counts['solved']+=bool(ok); counts['fail']+=not ok
        details[f'C{c}T12']={**counts,'rotations':rots}
        for k in totals: totals[k]+=counts[k]
    print({'totals':totals,'rotations':rot_total,'details':details})
if __name__=='__main__': emit_main()
