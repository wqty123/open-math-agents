# Independent aggregate integer audit for order8 obstruction on G=C5 join K3.
from itertools import product

def cost_size(s):return s*(s-1)//2-1

def aggregate_solutions():
    out=[]
    # First choose the AA-edge shape counts, then the BB-edge shape counts;
    # the AB equation determines ab in the innermost loop.
    for aa in range(6):
        for aab in range(6-aa):
            aabb=5-aa-aab
            for bb in range(4):
                for abb in range(4-bb):
                    for abbb in range(2):
                        if bb+abb+aabb+3*abbb!=3:continue
                        ab=15-2*aab-2*abb-4*aabb-3*abbb
                        if ab<0:continue
                        q=aa+bb+ab+aab+abb+aabb+abbb
                        xa=2*aa+ab+2*aab+abb+2*aabb+abbb
                        xb=2*bb+ab+aab+2*abb+2*aabb+3*abbb
                        out.append((aa,bb,ab,aab,abb,aabb,abbb,q,xa,xb))
    return out

def incidence_rows(total,n,lo,hi):
    if n==1:
        if lo<=total<=hi:yield (total,)
        return
    for x in range(lo,min(hi,total)+1):
        for rest in incidence_rows(total-x,n-1,lo,hi):yield (x,)+rest

def terminal_arithmetic(q,xa_total,xb_total):
    # A incidences are at least2; B incidences at least3.  Incidence cap is5.
    rows=[]
    for xa in incidence_rows(xa_total,5,2,5):
        for xb in incidence_rows(xb_total,3,3,5):
            xs=xa+xb
            lc=sum(cost_size(max(3,x)) for x in xs)
            ls=q+sum(max(0,3-x) for x in xs)
            if lc<=23 and ls>=12:rows.append((lc,ls,xa,xb))
    return rows

if __name__=='__main__':
    sols=aggregate_solutions()
    passing=[]
    for z in sols:
        vals=terminal_arithmetic(z[7],z[8],z[9])
        if vals:passing.append((z,vals))
    print('aggregate solutions',len(sols),'arithmetically passing',len(passing))
    for z,vals in passing:
        print(z,'incidence rows',len(vals),'unique patterns',sorted(set((x[0],x[1],tuple(sorted(x[2])),tuple(sorted(x[3]))) for x in vals)))
