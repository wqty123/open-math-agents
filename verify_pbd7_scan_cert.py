# Self-contained verifier for P7T1 PBD(7) exact-cover branching trie.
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

def verify(path='/tmp/r2h2handoff/pbd7_scan_cert.bin'):
    raw=open(path,'rb').read()
    if raw[:4]!=MAGIC:raise ValueError('bad magic')
    n,npairs,nsub,nnodes=struct.unpack('<BBHI',raw[4:12]);p=12
    en,epairs,epix,esub=build_pbd7()
    assert (n,npairs,nsub)==(en,len(epairs),len(esub))
    cliques=[]
    for z in range(nsub):
        sz=raw[p];p+=1
        ss=tuple(raw[p:p+sz]);p+=sz
        bm=struct.unpack('<I',raw[p:p+4])[0];p+=4
        cliques.append((ss,bm))
    assert cliques==esub
    full=(1<<npairs)-1
    counts={'nodes':0,'leaves':0,'dead':0,'branch':0,'pruned':0}
    pos=[p]
    def options(cov,inc,pair):
        a,b=epairs[pair]
        return [i for i,(ss,bm) in enumerate(esub)
                if a in ss and b in ss and not (bm&cov) and all(inc[x]+1<=5 for x in ss)]
    def parse(cov,inc,depth):
        counts['nodes']+=1
        q=pos[0]
        scov,sdepth,status,pair,nopt=struct.unpack('<IBBBB',raw[q:q+8]);pos[0]+=8
        assert scov==cov and sdepth==depth
        opts=[]
        for _ in range(nopt):
            ix=struct.unpack('<H',raw[pos[0]:pos[0]+2])[0];pos[0]+=2;opts.append(ix)
        if max(inc)>5:
            assert status==STATUS_PRUNED and pair==255 and not opts
            counts['pruned']+=1;return
        if cov==full:
            assert status==STATUS_LEAF and pair==255 and not opts
            counts['leaves']+=1;return
        pi=next(i for i in range(npairs) if not (cov>>i)&1)
        exp=options(cov,inc,pi)
        assert pair==pi and opts==exp
        if not exp:
            assert status==STATUS_DEAD
            counts['dead']+=1;return
        assert status==STATUS_BRANCH
        counts['branch']+=1
        for ix in opts:
            ss,bm=esub[ix];ni=inc[:]
            for x in ss:ni[x]+=1
            parse(cov|bm,ni,depth+1)
    parse(0,[0]*n,0)
    assert counts['nodes']==nnodes
    assert pos[0]==len(raw),(pos[0],len(raw))
    return counts

if __name__=='__main__':
    print('verified',verify())
