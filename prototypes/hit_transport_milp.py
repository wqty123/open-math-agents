#!/usr/bin/env python3
"""Exact hit-transport analyzer for n=13 finite EFL leaves.

Input JSON: {"blocks":[[...],...], "colors":[0,...], "k":5}
`colors[j]` is the large-block color of blocks[j].  The script computes
x(v), pair degree, minimum hit demand, color supports/capacities, then solves
the binary hit-assignment problem with scipy.optimize.milp.  It maximizes the
number of positive-demand vertices receiving at least one extra hit; the
remaining positive-demand vertices are exactly saturated.
"""
import json, sys
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

def analyze(blocks, colors, k, n=13):
    m=len(blocks)
    assert len(colors)==m
    xs=[]; deg=[]; need=[]
    for v in range(n):
        x=sum(len(b)-1 for b in blocks if v in b)
        xs.append(x); deg.append(12-x); need.append(max(0,(12-x)-(13-k)))
    supp=[]
    for c in range(k):
        U=set()
        for b,cc in zip(blocks,colors):
            if cc==c: U.update(b)
        supp.append(sorted(U))
    caps=[max(0,13-k-len(U)) for U in supp]
    vars_=[]; forbid=[]
    for v in range(n):
        bad=set()
        for c in range(k):
            if any(v in b and colors[j]==c for j,b in enumerate(blocks)): bad.add(c)
        forbid.append(bad)
        for c in range(k):
            if c not in bad: vars_.append((v,c))
    zpos={v:len(vars_)+q for q,v in enumerate([v for v in range(n) if deg[v]>=13-k])}
    N=len(vars_)+len(zpos)
    idx={x:i for i,x in enumerate(vars_)}
    A=lil_matrix((len(vars_)+len(zpos)+len(vars_)+len(zpos),N)) if False else None
    rows=[]; lbs=[]; ubs=[]
    # row demand: need_v + z_v <= sum y <= availability
    for v in range(n):
        row=[0.0]*N
        for c in range(k):
            if (v,c) in idx: row[idx[(v,c)]]=1.0
        if v in zpos: row[zpos[v]]=-1.0
        rows.append(row); lbs.append(float(need[v])); ubs.append(float(k-len(forbid[v])))
    # color capacities
    for c in range(k):
        row=[0.0]*N
        for v in range(n):
            if (v,c) in idx: row[idx[(v,c)]]=1.0
        rows.append(row); lbs.append(0.0); ubs.append(float(caps[c]))
    A=np.array(rows)
    cobj=np.zeros(N)
    for v,z in zpos.items(): cobj[z]=-1.0  # maximize extras/unsaturated
    integrality=np.ones(N)
    bounds=Bounds(np.zeros(N),np.ones(N))
    res=milp(cobj,constraints=LinearConstraint(A,lbs,ubs),bounds=bounds,integrality=integrality)
    if not res.success:
        return dict(feasible=False, xs=xs, deg=deg, need=need, supports=supp, capacities=caps,
                    total_demand=sum(need), positive_demand=sum(x>0 for x in need),saturation_risk=sum(x>=13-k for x in deg))
    y={}
    for (v,c),ii in idx.items():
        if res.x[ii]>.5: y.setdefault(v,[]).append(c)
    pos=[v for v in range(n) if deg[v]>=13-k]
    unsat=[v for v in pos if len(y.get(v,[]))>need[v]]
    sat=[v for v in pos if v not in unsat]
    return dict(feasible=True,xs=xs,deg=deg,need=need,supports=supp,capacities=caps,
                total_demand=sum(need),positive_demand=sum(x>0 for x in need),saturation_risk=len(pos),hits={str(kk):vv for kk,vv in y.items()},
                unsaturated=unsat,saturated=sat,saturated_count=len(sat),max_unsat=len(unsat))

if __name__=='__main__':
    data=json.load(open(sys.argv[1])) if len(sys.argv)>1 else {
      "blocks":[[0,1,2],[0,3,4],[5,6,7],[0,8,9],[1,3,8],[1,4,5],[4,6,10],[6,9,11],[2,3,9],[7,9,10],[5,10,11]],
      "colors":[3,0,4,1,4,1,2,0,2,3,5],
      "k":6}
    print(json.dumps(analyze(data['blocks'],data['colors'],data['k']),indent=2))
