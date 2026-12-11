# Numerically audit the algebraic leaf-minor recurrence for row0 orientation17951.
exec(open('/tmp/test_leaf_ratio.py').read().split('leaf=')[0])
leaf=12;bi=8;a,b=0,10
red=[row for i,row in enumerate(A) if i!=bi]
# columns in reduced recurrence retain original vertex indexing; leaf column is omitted in selected sets.
def borderedDet(unitv,q):
 # columns: all vertices except leaf,q; rows: 10 reduced rows + unit row e_unitv
 cols=[v for v in range(13) if v not in {leaf,q}]
 rows=[row[:] for row in red]
 er=[0]*13;er[unitv]=1;rows.append(er)
 return detmod([[row[c] for c in cols] for row in rows])
print('q fullD Ba Bb sum diff full-(Ba+Bb) full-(Ba-Bb)')
for q in [v for v in range(13) if v!=leaf]:
 cols=[v for v in range(13) if v not in {leaf,q}]
 full=detmod([[row[c] for c in cols] for row in A])
 Ba=borderedDet(a,q);Bb=borderedDet(b,q)
 print(q,full,Ba,Bb,(Ba+Bb)%13,(Ba-Bb)%13,(full-(Ba+Bb))%13,(full-(Ba-Bb))%13)
