# Finite linear-algebra audit of the antipodal sign-tetrahedron obstructions.
# Variables are signed representatives of antipodal pairs after center normalization.
from itertools import product

def rref_null(A,n):
    A=[r[:] for r in A];rank=0;piv=[]
    for c in range(n):
        p=next((r for r in range(rank,len(A)) if A[r][c]%13),None)
        if p is None:continue
        A[rank],A[p]=A[p],A[rank]
        inv=pow(A[rank][c]%13,-1,13)
        A[rank]=[(z*inv)%13 for z in A[rank]]
        for r in range(len(A)):
            if r!=rank and A[r][c]%13:
                f=A[r][c]%13
                A[r]=[(z-f*w)%13 for z,w in zip(A[r],A[rank])]
        piv.append(c);rank+=1
    free=[c for c in range(n) if c not in piv]
    basis=[]
    for fc in free:
        x=[0]*n;x[fc]=1
        for r,c in enumerate(piv):x[c]=(-A[r][fc])%13
        basis.append(x)
    return rank,basis

def ap_matrix(T,orient):
    # T entries are coefficient vectors in the variables.  orient selects midpoint index.
    z=T[orient];x=T[(orient+1)%3];y=T[(orient+2)%3]
    return [(x[i]+y[i]-2*z[i])%13 for i in range(len(z))]

def basis_vec(i,n):
    v=[0]*n;v[i]=1;return v

def coeff_triple(signs,n):
    # signs are (+1/-1, variable index) pairs in triple order.
    return [[sg*basis_vec(idx,n)[j] for j in range(n)] for sg,idx in signs]

def solutions(A,n):
    rank,bas=rref_null(A,n)
    out=[]
    for mask in range(1,13**len(bas)):
        q=mask;x=[0]*n
        for i in range(len(bas)):
            co=q%13;q//=13
            if co:
                for j in range(n):x[j]=(x[j]+co*bas[i][j])%13
        out.append(x)
    return rank,out

def distinct_antipodal(vals):
    return all(v%13!=0 for v in vals) and len({min(v%13,(-v)%13) for v in vals})==len(vals)

# BCF repeated-pair sign family, vertices ordered u,v,w.
sgn=lambda pairs:[[(s,i) for s,i in tri] for tri in pairs]
U=(1,0);V=(1,1);W=(1,2)
def neg(t):return ((-t[0])%2 or 1,t[1]) if False else (-t[0],t[1])
# Direct signed triples: (u,v,w), (-u,w,-v), (u,-w,-v).
bcf=[
 [(1,0),(1,1),(1,2)],
 [(-1,0),(1,2),(-1,1)],
 [(1,0),(-1,2),(-1,1)],
]
print('BCF obstruction orientation audit')
bad=0;tot=0
for orients in product(range(3),repeat=3):
    A=[ap_matrix(coeff_triple(bcf[i],3),orients[i]) for i in range(3)]
    rank,sol=solutions(A,3);tot+=1
    good=[x for x in sol if distinct_antipodal(x)]
    if good:
        print('counterexample orientation',orients,'rank',rank,'solutions',good[:3])
    else:bad+=1
print('bcf orientation systems with no valid distinct-antipodal solution',bad,'of',tot)

# ADEF four-pair family in variables a,d,e,f.  Existing faces and candidate faces.
# existing: (a,d,f), (-d,e,f), (-a,-e,f); candidate1: (a,-d,-e)
adef_base=[
 [(1,0),(1,1),(1,3)],
 [(-1,1),(1,2),(1,3)],
 [(-1,0),(-1,2),(1,3)],
]
cand1=[(1,0),(-1,1),(-1,2)]
cand2=[(-1,0),(1,1),(1,2)]
for cname,cand in [('cand1',cand1),('cand2',cand2)]:
    print('ADEF',cname,'orientation audit')
    bad=0;tot=0
    tris=adef_base+[cand]
    for orients in product(range(3),repeat=4):
        A=[ap_matrix(coeff_triple(tris[i],4),orients[i]) for i in range(4)]
        rank,sol=solutions(A,4);tot+=1
        good=[x for x in sol if distinct_antipodal(x)]
        if good:
            print('counterexample orientation',orients,'rank',rank,'solutions',good[:2])
        else:bad+=1
    print('adef',cname,'systems with no valid solution',bad,'of',tot)
