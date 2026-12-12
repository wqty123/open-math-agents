import numpy as np
# parse stream headers/records
b=open('/tmp/internalstream/full_scanstream_internal.bin','rb').read();pos=4;N=1147086;hdr=[];recs={}
dt=np.dtype([('p','<u4'),('cand','<u2'),('typ','u1'),('cost','u1'),('target','<u4'),('pad','u1',4),('perm','<u8')])
for z in range(N):
 cnt=int.from_bytes(b[pos+6:pos+10],'little');off=pos+10;pos+=10+24*cnt
 hdr.append((cnt,off))
# type0 parent/cand/dep
arr=[]
for cnt,off in hdr:
 if cnt:arr.append(np.frombuffer(b,dtype=dt,count=cnt,offset=off))
a=np.concatenate(arr);q=np.nonzero(a['typ']==0)[0]
par=np.zeros(N,dtype=np.int64);candd=np.zeros(N,dtype=np.uint16);dep=np.zeros(N,dtype=np.uint8)
for z in q:
 p=int(a[z]['p']);c=int(a[z]['target']);par[c]=p;candd[c]=int(a[z]['cand']);dep[c]=dep[p]+1
rows=np.zeros((N,11),dtype=np.uint16)
for i in range(1,N):
 d=int(dep[i]);pr=rows[par[i],:d-1];x=int(candd[i]);pp=int(np.searchsorted(pr,x))
 rows[i,:pp]=pr[:pp];rows[i,pp]=x
 if pp<d-1:rows[i,pp+1:d]=pr[pp:]
# numeric candidate list and index
candlist=[x for x in range(8192) if 3<=int(x).bit_count()<=5]
idx={m:i for i,m in enumerate(candlist)}
def insertrow(row,x):
 out=sorted(list(row)+[x]);return out
def tidx(row):return [idx[int(x)] for x in row]
def pack52(raw):
 mp=[(int(raw)>>(4*x))&15 for x in range(13)]
 return sum(mp[x]<<(5*x) for x in range(13))
ident=sum(x<<(5*x) for x in range(13))
z=3158;cnt,off=hdr[z];rs=np.frombuffer(b,dtype=dt,count=cnt,offset=off)
prow=list(map(int,rows[z,:dep[z]]))
entries=[];permmap={};plist=[]
children=[]
for e in rs:
 x=int(e['cand']);typ=int(e['typ']);raw=int(e['perm'])
 if typ==2:
  childrow=insertrow(prow,x);pk=ident
 else:
  tgt=int(e['target']);childrow=list(map(int,rows[tgt,:dep[tgt]]));pk=pack52(raw)
 if pk not in permmap:permmap[pk]=len(plist);plist.append(pk)
 entries.append((x,typ,permmap[pk],childrow,int(e['target']),raw))
 children.append(tuple(childrow))
uniq=[]
for c in children:
 if c not in uniq:uniq.append(c)
print('parent',z,'rows',prow,'t',tidx(prow),'entries',entries,'perms',[hex(x) for x in plist],'uniqchildren',uniq)
# Lean text
name=lambda z:f't{z}'
defs=[]
defs.append(f'def t{z} : List Nat := {tidx(prow)}')
for c in uniq:
 cn='c'+'_'.join(map(str,c))
 defs.append(f'def {cn} : List Nat := {tidx(c)}')
cnmap={c:'c'+'_'.join(map(str,c)) for c in uniq}
ws=[]
for x,typ,pi,cr,tgt,raw in entries:ws.append(f'({pi}, {cnmap[tuple(cr)]})')
permlines='def microPerms : List Nat :=\n  ['+', '.join(hex(x) for x in plist)+']'
wslines='def wsP : List (Nat × List Nat) :=\n  ['+', '.join(ws)+']'
nodes=f'def microNodes : List (List Nat × List (Nat × List Nat)) :=\n  [(t{z}, wsP)]'
membody=' || '.join(f'decide (t = {cnmap[c]})' for c in uniq)
mem=f'def memMicro (t : List Nat) : Bool :=\n  {membody}'
rowsthm=f'''theorem micro_rows :
    blocksOf [] (candList []) t{z} = {prow} := by
  decide +kernel
'''
childrows='\n'.join(f'''theorem rows_{cnmap[c]} :
    blocksOf [] (candList []) {cnmap[c]} = {list(c)} := by
  decide +kernel
''' for c in uniq)
text=f'''import E19m.SIUnionStepInterface

namespace E19UnifiedMicro{z}

open Finset E19Atomic E19AtomicMask E19Sat
open E19SISatStepInterface E19SIUnionStepInterface

{chr(10).join(defs)}

{permlines}

{wslines}

{nodes}

{mem}

{rowsthm}
{childrows}
set_option maxRecDepth 1000000 in
theorem micro_hsat :
    satOKSI [] (candList []) (candCost (candList []))
      microPerms memMicro microNodes = true := by
  decide +kernel

theorem micro_hperm : microPerms.all (permOK 13) = true := by
  decide +kernel

theorem micro_scan_step (B : Finset (Fin 13))
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK
      (stateOf [] (candList []) t{z}) B) :
    ∃ t', memMicro t' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      stateOf [] (candList []) t' =
        img e' (insert B (stateOf [] (candList []) t{z})) :=
  sat_step_SI_node_entry micro_hsat rfl micro_hperm t{z} wsP (by simp [microNodes]) B hscan

#print axioms micro_scan_step
#print axioms micro_hsat

end E19UnifiedMicro{z}
'''
open('/tmp/UnifiedMicro3158.lean','w').write(text)
