#!/usr/bin/env python3
# Compressed order8 obstruction audit: corrected 63-shape arithmetic,
# capacity-signature incidence filtering, orientation tests, and the two small residual scans.
import itertools
from scan_order8_shape_vectors import scan,vec

# tuple order everywhere: aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb
def aggregate_vectors():
    sol=[]
    for aa in range(6):
     for aab in range(6):
      for aabb in range(6):
       for aabbb in range(6):
        if aa+aab+aabb+aabbb!=5:continue
        for bb in range(4):
         for abb in range(4):
          for bbb in range(2):
           for abbb in range(2):
            if bb+abb+aabb+3*bbb+3*abbb+3*aabbb!=3:continue
            ab=15-2*aab-2*abb-4*aabb-3*abbb-6*aabbb
            if ab>=0:sol.append((aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb))
    return sol

def totals(z):
    aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb=z
    q=sum(z)
    xa=2*aa+ab+2*aab+abb+2*aabb+abbb+2*aabbb
    xb=2*bb+ab+3*bbb+aab+2*abb+2*aabb+3*abbb+3*aabbb
    return q,xa,xb

def compcaps(total,caps,lo):
    if not caps:return total==0
    c=caps[0]
    return any(compcaps(total-x,caps[1:],lo) for x in range(lo,min(c,total)+1))

def incidence_feasible(z,caps):
    q,xa,xb=totals(z)
    return compcaps(xa,caps[:5],2) and compcaps(xb,caps[5:],3)

def high_support(z):
    # cost22/cost23 signatures both have total block sizes 26.
    q,xa,xb=totals(z)
    return q+26-xa-xb

contrib={'aa':0,'aab':1,'aabb':2,'aabbb':3}
wt={'ab':1,'abb':2,'abbb':3}
def orientation_viable(z):
    aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb=z
    types=['aa']*aa+['aab']*aab+['aabb']*aabb+['aabbb']*aabbb
    singles=['ab']*ab+['abb']*abb+['abbb']*abbb
    count=0
    for seq in set(itertools.permutations(types)):
        req=[];bad=False
        for v in range(5):
            c=contrib[seq[(v-1)%5]]+contrib[seq[v]]
            if c>3:bad=True;break
            req.append(3-c)
        if bad:continue
        if sum(req)!=sum(wt[x] for x in singles):continue
        for positions in itertools.product(range(5),repeat=len(singles)):
            got=[0]*5
            for sh,p in zip(singles,positions):got[p]+=wt[sh]
            if tuple(got)==tuple(req):
                count+=1
                break
    return count

PATTERNS={
'all3':[3]*8,
'one4A':[4,3,3,3,3,3,3,3],
'one4B':[3,3,3,3,3,4,3,3],
'two4AA':[4,4,3,3,3,3,3,3],
'two4AB':[4,3,3,3,3,4,3,3],
'two4BB':[3,3,3,3,3,4,4,3],
'one5A':[5,3,3,3,3,3,3,3],
'one5B':[3,3,3,3,3,5,3,3],
}
A=(0,1,1,3,0,0,2,0,0)
B=(1,1,0,2,1,0,2,0,0)
C=(1,3,0,3,0,0,0,0,1)
D=(2,3,0,0,0,0,3,0,0)
E=(0,2,0,5,0,0,0,1,0)
F=(1,1,0,3,2,0,1,0,0)
G=(2,3,0,1,1,0,2,0,0)
H=(2,5,0,2,0,0,0,0,1)
KEY={'A':A,'B':B,'C':C,'D':D,'E':E,'F':F,'G':G,'H':H}

def main():
    sols=aggregate_vectors()
    print('aggregate vectors',len(sols))
    for name,caps in PATTERNS.items():
        fs=[z for z in sols if incidence_feasible(z,caps)]
        print(name,'incidence-feasible',len(fs),'supports',sorted((high_support(z),z) for z in fs))
    print('orientation viability')
    for k,z in KEY.items():print(k,z,orientation_viable(z))
    print('residual relaxed scans')
    for k in ('F','G'):
        n,s=scan(vec(*KEY[k]));print(k,KEY[k],'nodes',n,'solutions',len(s))
    print('positive controls')
    for z in [(1,3,1,2,0,0,2,0,0),(2,3,0,2,2,0,1,0,0)]:
        n,s=scan(vec(*z));print(z,'nodes',n,'solutions',len(s))
if __name__=='__main__':main()
