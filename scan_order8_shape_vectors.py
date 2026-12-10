#!/usr/bin/env python3
# Shape-count constrained exact-cover replay for the corrected order8 aggregate classes.
from itertools import combinations
from collections import Counter

A=range(5);B=range(5,8)
# edge bit order: AA cycle, BB triangle, then AB in lexicographic order
edges=[];eid={}
for i in range(5):
    e=tuple(sorted((i,(i+1)%5)));eid[e]=len(edges);edges.append(e)
for e in combinations(B,2):eid[e]=len(edges);edges.append(e)
for a in A:
    for b in B:
        e=(a,b);eid[e]=len(edges);edges.append(e)

def canon(e):return tuple(sorted(e))
def shape(vs):
    a=sum(x<5 for x in vs);b=len(vs)-a
    return 'a'*a+'b'*b
# all actual cliques in C5 join K3 with a<=2,b<=3,size>=2
cands=[]
for a in range(3):
    for b in range(4):
        if a+b<2:continue
        for av in combinations(A,a):
            for bv in combinations(B,b):
                vs=tuple(sorted(av+bv))
                # in this join graph every cross edge exists; within A chosen pair must be a C5 edge
                if a==2 and canon(av) not in eid:continue
                em=0
                for e in combinations(vs,2):em|=1<<eid[canon(e)]
                cands.append({'vs':vs,'shape':shape(vs),'em':em,'a':a,'b':b})
print('candidates',len(cands))

def scan(counts):
    rem=dict(counts);nodes=0;sols=[]
    byedge={i:[] for i in range(len(edges))}
    for ix,c in enumerate(cands):
        if rem.get(c['shape'],0)<=0:continue
        for e in combinations(c['vs'],2):
            byedge[eid[canon(e)]].append(ix)
    def feasible_rem():
        # very light exact aggregate residual equations check
        need=[0,0,0]
        got=[0,0,0]
        # just total remaining clique count cannot exceed remaining edge count is useless; omit
        return True
    def rec(cov,depth,chosen):
        nonlocal nodes
        nodes+=1
        if all(v==0 for v in rem.values()):
            if cov==(1<<len(edges))-1:sols.append(tuple(chosen))
            return
        # choose uncovered edge with fewest currently compatible candidates
        beste=None;best=None
        for ei in range(len(edges)):
            if cov>>ei&1:continue
            opts=[]
            for ix in byedge[ei]:
                c=cands[ix];sh=c['shape']
                if rem.get(sh,0)<=0:continue
                if c['em']&cov:continue
                opts.append(ix)
            if best is None or len(opts)<len(best):beste=ei;best=opts
            if best==[]:break
        if not best:return
        for ix in best:
            c=cands[ix];sh=c['shape']
            rem[sh]-=1;chosen.append(ix)
            rec(cov|c['em'],depth+1,chosen)
            chosen.pop();rem[sh]+=1
    rec(0,0,[])
    return nodes,sols

def vec(aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb):
    return {'aa':aa,'ab':ab,'bb':bb,'aab':aab,'abb':abb,'bbb':bbb,'aabb':aabb,'abbb':abbb,'aabbb':aabbb}
classes=[
 ('A',(0,1,1,3,0,0,2,0,0)),
 ('B',(1,1,0,2,1,0,2,0,0)),
 ('C',(1,3,0,3,0,0,0,0,1)),
 ('D',(2,3,0,0,0,0,3,0,0)),
]
if __name__=='__main__':
    for name,z in classes:
        nodes,sols=scan(vec(*z))
        print(name,z,'nodes',nodes,'solutions',len(sols))
