from pathlib import Path
import re,json,sys
sys.setrecursionlimit(10000)
repo=Path('/home/ubuntu/repos/oma-r2h2')
proofs={p.name[:-5]:p for p in (repo/'proofs').glob('Erdos19.erdos_19.R2.H2.R1*.lean')}
reds={}
for p in (repo/'reductions').glob('Erdos19.erdos_19.R2.H2.R1*.lean'):
    name=p.name[:-5]
    m=re.match(r'(.+)\.R([12])$',name)
    if m: reds.setdefault(m.group(1),[]).append((int(m.group(2)),name,p))
for v in reds.values(): v.sort()
from functools import lru_cache
@lru_cache(None)
def solve(node):
    if node in proofs:
        return (1,['proofs/'+node+'.lean'],[],'proof')
    if node in reds:
        best=None
        for rk,rname,p in reds[node]:
            text=p.read_text()
            hs=sorted(set(int(x) for x in re.findall(r'\ndef H([1-4])\s*:',text)))
            if not hs: continue
            cost=1; arts=['reductions/'+rname+'.lean']; miss=[]
            for h in hs:
                c,a,m2,_=solve(f'{node}.R{rk}.H{h}')
                cost+=c; arts+=a; miss+=m2
            cand=(cost,arts,miss,f'R{rk}')
            if best is None or (len(miss),cost)<(len(best[2]),best[0]): best=cand
        if best: return best
    return (0,[],[node],'missing')
roots=['Erdos19.erdos_19.R2.H2.R1.H1','Erdos19.erdos_19.R2.H2.R1.H2']
allarts=[]; allmiss=[]; byroot={}
for root in roots:
    c,a,m,ch=solve(root)
    byroot[root]={'artifact_count':c,'open_frontier_leaves':m,'choice':ch}
    allarts+=a; allmiss+=m
out={'artifacts':sorted(set(allarts)),'missing':sorted(set(allmiss)),'byroot':byroot}
(repo/'r2h2_minimal.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print('artifacts',len(out['artifacts']),'missing',len(out['missing']))
print('missing')
for x in out['missing']: print(x)
