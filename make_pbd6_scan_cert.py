# Generate P6T1 exact-cover branching-trie certificate for PBD(6).
import struct
from itertools import combinations

MAGIC=b'P6T1'
STATUS_DEAD=0
STATUS_LEAF=1
STATUS_BRANCH=2

def build_pbd6():
    n=6
    pairs=list(combinations(range(n),2))
    pair_index={p:i for i,p in enumerate(pairs)}
    subsets=[]
    for r in range(2,n+1):
        for ss in combinations(range(n),r):
            bm=0
            for p in combinations(ss,2):bm|=1<<pair_index[p]
            subsets.append((ss,bm))
    return n,pairs,pair_index,subsets

N,PAIRS,PAIR_INDEX,SUBSETS=build_pbd6()
FULL=(1<<len(PAIRS))-1

def scan_stats():
    stats={'nodes':0,'leaves':0,'dead':0,'branch':0}
    def rec(cov):
        stats['nodes']+=1
        if cov==FULL:stats['leaves']+=1;return
        pi=next(i for i in range(len(PAIRS)) if not (cov>>i)&1)
        a,b=PAIRS[pi]
        opts=[i for i,(ss,bm) in enumerate(SUBSETS) if a in ss and b in ss and not (bm&cov)]
        if not opts:stats['dead']+=1;return
        stats['branch']+=1
        for ix in opts:rec(cov|SUBSETS[ix][1])
    rec(0)
    return stats

def make_cert():
    nodes=[]
    def rec(cov,depth=0):
        pos=len(nodes)
        nodes.append(None)
        if cov==FULL:
            nodes[pos]=(cov,depth,STATUS_LEAF,255,[])
            return
        pi=next(i for i in range(len(PAIRS)) if not (cov>>i)&1)
        a,b=PAIRS[pi]
        opts=[i for i,(ss,bm) in enumerate(SUBSETS) if a in ss and b in ss and not (bm&cov)]
        if not opts:
            nodes[pos]=(cov,depth,STATUS_DEAD,pi,[])
            return
        nodes[pos]=(cov,depth,STATUS_BRANCH,pi,opts)
        for ix in opts:rec(cov|SUBSETS[ix][1],depth+1)
    rec(0)
    out=bytearray(MAGIC)
    out+=struct.pack('<BBHI',N,len(PAIRS),len(SUBSETS),len(nodes))
    for ss,bm in SUBSETS:
        out+=struct.pack('<B',len(ss))+bytes(ss)+struct.pack('<H',bm)
    for cov,depth,status,pair,opts in nodes:
        # depth is redundant but helps arithmetic/debugging; pair mask needs only uint16 but reserve uint32
        out+=struct.pack('<IBBB',cov,depth,status,pair)+struct.pack('<B',len(opts))
        for ix in opts:out+=struct.pack('<H',ix)
    return bytes(out),nodes

if __name__=='__main__':
    print('scan stats',scan_stats())
    raw,nodes=make_cert()
    assert len(nodes)==scan_stats()['nodes']
    open('/tmp/r2h2handoff/pbd6_scan_cert.bin','wb').write(raw)
    print('nodes',len(nodes),'subsets',len(SUBSETS),'bytes',len(raw))
