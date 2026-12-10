# Self-contained verifier for P6T1 PBD(6) exact-cover branching trie.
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

def verify(path='/tmp/r2h2handoff/pbd6_scan_cert.bin'):
    raw=open(path,'rb').read()
    if raw[:4]!=MAGIC:raise ValueError('bad magic')
    n,npairs,nsub,nnodes=struct.unpack('<BBHI',raw[4:12]);p=12
    en,epairs,epix,esub=build_pbd6()
    assert (n,npairs)==(en,len(epairs))
    cliques=[]
    for z in range(nsub):
        sz=raw[p];p+=1
        ss=tuple(raw[p:p+sz]);p+=sz
        bm=struct.unpack('<H',raw[p:p+2])[0];p+=2
        cliques.append((ss,bm))
    assert cliques==esub
    full=(1<<npairs)-1
    counts={'nodes':0,'leaves':0,'dead':0,'branch':0}
    # use mutable p because nested nonlocal assignment to outer local is awkward in script function
    nonlocal_p=[p]
    def parse(cov,depth):
        counts['nodes']+=1
        q=nonlocal_p[0]
        scov,sdepth,status,pair,nopt=struct.unpack('<IBBBB',raw[q:q+8]);nonlocal_p[0]+=8
        assert scov==cov and sdepth==depth,(scov,cov,sdepth,depth)
        opts=[]
        for _ in range(nopt):
            ix=struct.unpack('<H',raw[nonlocal_p[0]:nonlocal_p[0]+2])[0];nonlocal_p[0]+=2;opts.append(ix)
        if cov==full:
            assert status==STATUS_LEAF and pair==255 and not opts
            counts['leaves']+=1;return
        pi=next(i for i in range(npairs) if not (cov>>i)&1)
        a,b=epairs[pi]
        exp=[i for i,(ss,bm) in enumerate(esub) if a in ss and b in ss and not (bm&cov)]
        assert pair==pi and opts==exp,(pair,pi,opts,exp)
        if not exp:
            assert status==STATUS_DEAD
            counts['dead']+=1;return
        assert status==STATUS_BRANCH
        counts['branch']+=1
        for ix in opts:parse(cov|esub[ix][1],depth+1)
    parse(0,0)
    assert counts['nodes']==nnodes,(counts,nnodes)
    assert nonlocal_p[0]==len(raw),(nonlocal_p[0],len(raw))
    return counts

if __name__=='__main__':
    print('verified',verify())
