#!/usr/bin/env python3
# Corrected aggregate integer audit for order8 obstruction on G=C5 join K3.
# Includes all nine possible clique shapes, including bbb and aabbb.

def cost_size(s):return s*(s-1)//2-1

def aggregate_solutions():
    out=[]
    # tuple order: aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb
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
                                    if ab<0:continue
                                    q=aa+ab+bb+aab+abb+bbb+aabb+abbb+aabbb
                                    xa=2*aa+ab+2*aab+abb+2*aabb+abbb+2*aabbb
                                    xb=2*bb+ab+3*bbb+aab+2*abb+2*aabb+3*abbb+3*aabbb
                                    out.append((aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb,q,xa,xb))
    return out

def incidence_rows(total,n,lo,hi):
    if n==1:
        if lo<=total<=hi:yield (total,)
        return
    for x in range(lo,min(hi,total)+1):
        for rest in incidence_rows(total-x,n-1,lo,hi):yield (x,)+rest

def exact_noextra_possible(xs,q):
    # Exact m=8/no-extra arithmetic: choose actual sizes s_v in max(3,x_v)..5,
    # cost<=23, and support=q+sum(s_v-x_v) in {12,13}.
    base=[max(3,x) for x in xs]
    bc=sum(cost_size(s) for s in base)
    bs=q+sum(s-x for s,x in zip(base,xs))
    dp={(0,0)}
    for b in base:
        opts=[(0,0)]
        if b==3:opts += [(3,1),(7,2)]   # 3->4, 3->5
        elif b==4:opts += [(4,1)]       # 4->5
        nd=set()
        for dc,ds in dp:
            for c,s in opts:nd.add((dc+c,ds+s))
        dp=nd
    return sorted((bc+dc,bs+ds) for dc,ds in dp if bc+dc<=23 and bs+ds in (12,13))

def passing_noextra():
    out=[]
    for z in aggregate_solutions():
        q,xa_total,xb_total=z[9],z[10],z[11]
        rows=[]
        for xa in incidence_rows(xa_total,5,2,5):
            for xb in incidence_rows(xb_total,3,3,5):
                pos=exact_noextra_possible(xa+xb,q)
                if pos:rows.append((xa,xb,pos))
        if rows:out.append((z,rows))
    return out

if __name__=='__main__':
    sols=aggregate_solutions();rows=passing_noextra()
    print('aggregate solutions',len(sols),'exact no-extra arithmetic passing',len(rows))
    for z,v in rows:print(z[:9],'q,XA,XB',z[9:],'incidence rows',len(v))
