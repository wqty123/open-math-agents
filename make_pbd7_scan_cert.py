# Generate P7T1 exact-cover branching-trie certificate for PBD(7), with incidence<=5 pruning.
import struct
from itertools import combinations

MAGIC=b'P7T1'
STATUS_DEAD=0
STATUS_LEAF=1
STATUS_BRANCH=2
STATUS_PRUNED=3

def build_pbd7():
    n=7
    pairs=list(combinations(range(n),2))
    pair_index={p:i for i,p in enumerate(pairs)}
    subsets=[]
    for r in range(2,n+1):
        for ss in combinations(range(n),r):
            bm=0
            for p in combinations(ss,2):bm|=1<<pair_index[p]
            subsets.append((ss,bm))
    return n,pairs,pair_index,subsets

N,PAIRS,PAIR_INDEX,SUBSETS=build_pbd7()
FULL=(1<<len(PAIRS))-1

def options(cov,inc,pair):
    a,b=PAIRS[pair]
    return [i for i,(ss,bm) in enumerate(SUBSETS)
            if a in ss and b in ss and not (bm&cov) and all(inc[x]+1<=5 for x in ss)]

def scan_stats():
    stats={'nodes':0,'leaves':0,'dead':0,'branch':0,'pruned':0}
    def rec(cov,inc):
        stats['nodes']+=1
        if max(inc)>5:stats['pruned']+=1;return
        if cov==FULL:stats['leaves']+=1;return
        pi=next(i for i in range(len(PAIRS)) if not (cov>>i)&1)
        opts=options(cov,inc,pi)
        if not opts:stats['dead']+=1;return
        stats['branch']+=1
        for ix in opts:
            ss,bm=SUBSETS[ix];ni=inc[:]
            for x in ss:ni[x]+=1
            rec(cov|bm,ni)
    rec(0,[0]*N)
    return stats

def make_cert():
    nodes=[]
    def rec(cov,inc,depth=0):
        pos=len(nodes);nodes.append(None)
        if max(inc)>5:
            nodes[pos]=(cov,depth,STATUS_PRUNED,255,[]);return
        if cov==FULL:
            nodes[pos]=(cov,depth,STATUS_LEAF,255,[]);return
        pi=next(i for i in range(len(PAIRS)) if not (cov>>i)&1)
        opts=options(cov,inc,pi)
        if not opts:
            nodes[pos]=(cov,depth,STATUS_DEAD,pi,[]);return
        nodes[pos]=(cov,depth,STATUS_BRANCH,pi,opts)
        for ix in opts:
            ss,bm=SUBSETS[ix];ni=inc[:]
            for x in ss:ni[x]+=1
            rec(cov|bm,ni,depth+1)
    rec(0,[0]*N)
    out=bytearray(MAGIC)
    out+=struct.pack('<BBHI',N,len(PAIRS),len(SUBSETS),len(nodes))
    for ss,bm in SUBSETS:
        out+=struct.pack('<B',len(ss))+bytes(ss)+struct.pack('<I',bm)
    for cov,depth,status,pair,opts in nodes:
        out+=struct.pack('<IBBBB',cov,depth,status,pair,len(opts))
        for ix in opts:out+=struct.pack('<H',ix)
    return bytes(out),nodes

if __name__=='__main__':
    print('scan stats',scan_stats())
    raw,nodes=make_cert()
    open('/tmp/r2h2handoff/pbd7_scan_cert.bin','wb').write(raw)
    print('nodes',len(nodes),'subsets',len(SUBSETS),'bytes',len(raw))
