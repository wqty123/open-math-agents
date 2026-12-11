"""Audit that every depth-11/support-13 row has a block-to-vertex SDR.

Rows are read in the reference-package convention: zero-based order among lines with
support mask 1fff.  Uses scipy maximum bipartite matching.
"""
import scipy.sparse as sp
import scipy.sparse.csgraph as cg
import time

rows=[]
for line in open('/tmp/d11ref/d11s13_reference_pkg/biglines_K5_d11.txt'):
    p=line.split()
    if p[1]=='1fff':
        rows.append([int(x) for x in p[2:13]])

st=time.time(); bad=[]
for z,ms in enumerate(rows):
    data=[];ri=[];cj=[]
    for i,m in enumerate(ms):
        for v in range(13):
            if m>>v&1:
                data.append(1);ri.append(i);cj.append(v)
    mat=sp.csr_matrix((data,(ri,cj)),shape=(11,13))
    match=cg.maximum_bipartite_matching(mat,perm_type='column')
    if sum(x>=0 for x in match)<11:
        bad.append(z)
print(f'rows {len(rows)} sdr {len(rows)-len(bad)} bad {len(bad)} time {time.time()-st:.3f}')
print('badfirst',bad[:20])
