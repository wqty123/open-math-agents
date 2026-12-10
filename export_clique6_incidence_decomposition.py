import json
from itertools import combinations, permutations

# Exact-cover/canonical PBD machinery, independent of generated solution table.
V=range(6)
pairs=list(combinations(V,2))
pairbit={p:1<<i for i,p in enumerate(pairs)}
full=(1<<15)-1
subs=[]
for r in range(2,7):
    for ss0 in combinations(V,r):
        ss=set(ss0);bm=0
        for a,b in combinations(sorted(ss),2): bm|=pairbit[(a,b)]
        subs.append((frozenset(ss),bm))

def gen_pbd(cov=0,chosen=()):
    if cov==full:
        yield frozenset(chosen); return
    for pi,(a,b) in enumerate(pairs):
        if not (cov>>pi)&1: break
    for ss,bm in subs:
        if a in ss and b in ss and not (bm&cov):
            yield from gen_pbd(cov|bm,chosen+(ss,))

def permute_design(P,perm):
    return frozenset(frozenset(perm[x] for x in q) for q in P)

def canon_design(P):
    return min(tuple(sorted(tuple(sorted(q)) for q in permute_design(P,perm))) for perm in permutations(range(6)))

def permute_private(p,perm):
    z=[0]*6
    for i,x in enumerate(p): z[perm[i]]=x
    return tuple(z)

def canon_dp(P,p):
    return min((tuple(sorted(tuple(sorted(x)) for x in permute_design(P,perm))),permute_private(p,perm))
               for perm in permutations(range(6)))

def cost(s): return s*(s-1)//2-1

# Label the ten canonical designs in the structural census order.
reps={
'D0': ['01','02','03','04','05','12','13','14','15','23','24','25','34','35','45'],
'D1': ['01','02','03','04','05','12','13','14','15','23','24','25','345'],
'D2': ['01','02','03','04','05','12','13','14','15','2345'],
'D3': ['01','02','03','04','05','12','13','145','234','25','35'],
'D4': ['01','02','03','04','05','12345'],
'D5': ['01','02','03','045','12','134','15','235','24'],
'D6': ['01','02','03','045','123','14','15','24','25','34','35'],
'D7': ['01','02','03','045','1234','15','25','35'],
'D8': ['01','023','045','124','135','25','34'],
'D9': ['012345'],
}
def parse_group(s): return frozenset(map(int,s))
repkeys={}
for lab,xs in reps.items():
    P=frozenset(parse_group(x) for x in xs)
    repkeys[canon_design(P)]=lab

# Build the canonical filler table independently, preserving first representative.
solkeys={}
for P in gen_pbd():
    c=canon_design(P)
    d=[sum(i in q for q in P) for i in V]
    def rec(i,pp):
        if i==6:
            ss=[d[j]+pp[j] for j in V]
            C=sum(cost(x) for x in ss)
            if C>23: return
            sup=len(P)+sum(pp)
            if sup>13: return
            key=canon_dp(P,tuple(pp))
            solkeys.setdefault(key,(P,tuple(pp),ss,C,sup))
            return
        for x in range(max(0,3-d[i]),5-d[i]+1): rec(i+1,pp+[x])
    rec(0,[])
ordered=sorted(solkeys.items())
key_to_solution={key:i for i,(key,val) in enumerate(ordered)}

core_to_solution={0:7,1:12,2:10,3:2,4:3,5:16,6:15,7:13,8:9,9:8,10:1,11:5,12:6,13:17,14:0}
rows=[]
for line in open('/tmp/proofcert/reconstructed_clique6_cores.txt'):
    p=line.split(); ci=int(p[0][4:]); masks=list(map(int,p[2:]))
    blocks=[[v for v in range(13) if (m>>v)&1] for m in masks]
    inc={v:tuple(i for i,b in enumerate(blocks) if v in b) for v in sorted(set().union(*map(set,blocks)))}
    design={v:q for v,q in inc.items() if len(q)>=2}
    private={v:q[0] for v,q in inc.items() if len(q)==1}
    # Group identical incidence rows just in case duplicate geometric points cannot occur; keys remain vertices.
    P=frozenset(frozenset(q) for q in design.values())
    dkey=canon_design(P)
    d=[sum(i in q for q in P) for i in V]
    pp=[]
    for i in V:
        pp.append(sum(1 for v,bi in private.items() if bi==i))
    dpkey=canon_dp(P,tuple(pp))
    si=key_to_solution.get(dpkey)
    sizes=[len(b) for b in blocks]
    rows.append({
        'core':ci,
        'solution_index':si,
        'expected_solution_index':core_to_solution[ci],
        'design_type':repkeys.get(dkey),
        'blocks':blocks,
        'masks':masks,
        'sizes':sizes,
        'cost':sum(cost(x) for x in sizes),
        'support':len(inc),
        'intersection_points':[{'vertex':v,'incident_core_blocks':list(q)} for v,q in sorted(design.items())],
        'private_vertices':[{'vertex':v,'core_block':bi} for v,bi in sorted(private.items())],
        'incidence_vector_in_core_order':d,
        'private_counts_in_core_order':pp,
        'design_dp_key_matches_expected':si==core_to_solution[ci],
    })

out={'format':'clique6-incidence-decomposition-v1','rows':rows}
open('/tmp/r2h2handoff/clique6_incidence_decomposition.json','w').write(json.dumps(out,indent=2))
print('rows',len(rows),'all_expected',all(r['design_dp_key_matches_expected'] for r in rows))
print([(r['core'],r['solution_index'],r['design_type'],r['cost'],r['support']) for r in rows])
