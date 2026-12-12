import struct,sys
sh=int(sys.argv[1]) if len(sys.argv)>1 else 0
p=f'/tmp/e19scanprod/packed_scan_internal_nodes_cap16384_v4/shard{sh}.swb4';bin_data=open(p,'rb').read()
ver,shard,np,npe,ne,bw,lines=struct.unpack_from('<7I',bin_data,12);po,mo,ro,wo,total=struct.unpack_from('<5Q',bin_data,40)
perms=list(struct.unpack_from('<'+'Q'*npe,bin_data,po));rowdata=bin_data[ro:wo];witdata=bin_data[wo:]
def limbs(data):
 x=int.from_bytes(data,'little');n=(len(data)*8+63)//64;return [(x>>(64*i))&((1<<64)-1) for i in range(n)]
def lst(xs,per=8):
 return '\n'.join('    '+', '.join(hex(v) for v in xs[i:i+per])+(',' if i+per<len(xs) else '') for i in range(0,len(xs),per))
def optlist(name,xs):return f'set_option maxRecDepth 1000000 in\ndef {name} : List Nat := [\n{lst(xs)}]\n'
# permutation blocks of 64 entries, packed as 65-bit words
B=64;blocks=[]
for st in range(0,len(perms),B):
 vals=perms[st:st+B];x=0
 for i,v in enumerate(vals):x|=v<<(65*i)
 n=(len(vals)*65+63)//64;blocks.append([(x>>(64*i))&((1<<64)-1) for i in range(n)])
def flat(xs):return '['+', '.join(hex(v) for v in xs)+']'
def block_expr(lo,hi):
 if hi-lo==1:return flat(blocks[lo])
 mid=(lo+hi)//2
 return f'(if bi < {mid} then {block_expr(lo,mid)} else {block_expr(mid,hi)})'
btree=block_expr(0,len(blocks))
# metadata
metas=[]
for i in range(np):metas.append(struct.unpack_from('<IBBH',bin_data,mo+8*i))
# independent decode spots
def getbits(data,pos,n):
 x=int.from_bytes(data,'little');return (x>>pos)&((1<<n)-1)
# choose nonzero-row node positions
pos=[];lp=wp=0
for st,k,z,ec in metas:pos.append((lp,wp,k,ec));lp+=k;wp+=ec
ri=next(i for i,x in enumerate(pos) if x[2]>=2);wi0=next(i for i,x in enumerate(pos) if x[3]>=2);mid=pos[max(ri,len(pos)//2)];last=pos[-1];first=pos[ri];wfirst=pos[wi0]
def rowval(pp,j):return getbits(rowdata,(pp[0]+j)*13,13)
def witval(pp,j):return getbits(witdata,(pp[1]+j)*bw,bw)
# permutation spots
pids=[0,npe//2,npe-1]
rl=limbs(rowdata);wl=limbs(witdata)
src=f'''import SIUnionRowsStepInterface

namespace ScanStreamV4Shard{sh}PayloadCanary

open E19SIUnionRowsStepInterface E19Atomic E19Sat E19AtomicMask

def laneMask65 : Nat := 0x1ffffffffffffffff
def laneOnes : Nat := 0x1084210842108421
def laneHigh : Nat := 0x10842108421084210
def laneThrees : Nat := 0x318c6318c6318c63
def laneModulus : Nat := 0x20000000000000000

def rot65 (w k : Nat) : Nat :=
  (((w >>> (5*k)) ||| (w <<< (65 - 5*k))) &&& laneMask65)

def zeroLanePresent (z : Nat) : Bool :=
  decide (((((z + laneModulus - laneOnes) &&& laneMask65) &&& (laneMask65 ^^^ z) &&& laneHigh)) != 0)

def distinctRot (w : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (! zeroLanePresent (w ^^^ rot65 w (13-(k+1)))) && distinctRot w k

def permOKConst (w : Nat) : Bool :=
  decide ((w &&& laneHigh) = 0) &&
  decide (((w + laneThrees) &&& laneHigh) = 0) &&
  distinctRot w 12

def permCount : Nat := {npe}
def scanNodeCount : Nat := {np}
def internalWitnessCount : Nat := {ne}
def witnessWidth : Nat := {bw}
def lineCount : Nat := {lines}

{optlist('rowBitLimbs',rl)}
{optlist('witnessBitLimbs',wl)}
{optlist('scanNodeLineCounts',[x[1] for x in metas])}
{optlist('scanNodeInternalCounts',[x[2] for x in metas])}
set_option maxRecDepth 1000000 in
def permBlock (bi : Nat) : List Nat := {btree}

def bitAt (xs : List Nat) (pos width : Nat) : Nat :=
  let li := pos / 64
  let off := pos % 64
  let lo := (xs.getD li 0) >>> off
  let hi := if off + width ≤ 64 then 0 else (xs.getD (li+1) 0) <<< (64-off)
  (lo ||| hi) &&& (2^width - 1)

def rowAt (lineIdx : Nat) : Nat := bitAt rowBitLimbs (13*lineIdx) 13
def witnessAt (eventIdx : Nat) : Nat := bitAt witnessBitLimbs (witnessWidth*eventIdx) witnessWidth
def permAt (pid : Nat) : Nat := bitAt (permBlock (pid/64)) ((pid%64)*65) 65

theorem row_spot0 : rowAt {first[0]} = {rowval(first,0)} ∧ rowAt {first[0]+1} = {rowval(first,1)} := by
  decide +kernel
theorem row_spot_mid : rowAt {mid[0]} = {rowval(mid,0)} ∧ rowAt {mid[0]+1} = {rowval(mid,1) if mid[2]>1 else rowval(mid,0)} := by
  decide +kernel
theorem row_spot_last : rowAt {last[0]} = {rowval(last,0)} ∧ rowAt {last[0]+1} = {rowval(last,1) if last[2]>1 else rowval(last,0)} := by
  decide +kernel
theorem witness_spot0 : witnessAt {wfirst[1]} = {witval(wfirst,0)} ∧ witnessAt {wfirst[1]+1} = {witval(wfirst,1)} := by
  decide +kernel
theorem witness_spot_last : witnessAt {last[1]} = {witval(last,0)} ∧ witnessAt {last[1]+1} = {witval(last,1) if last[3]>1 else witval(last,0)} := by
  decide +kernel
theorem perm_spot : permAt {pids[0]} = {hex(perms[pids[0]])} ∧ permAt {pids[1]} = {hex(perms[pids[1]])} ∧ permAt {pids[2]} = {hex(perms[pids[2]])} := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem all_perms_valid_const : (List.range permCount).all (fun i => permOKConst (permAt i)) = true := by
  decide +kernel

end ScanStreamV4Shard{sh}PayloadCanary
'''
out=f'/tmp/ScanStreamV4Shard{sh}PayloadCanary.lean';open(out,'w').write(src)
print(out,len(src),'nodes',np,'perms',npe,'events',ne,'lines',lines,'blocks',len(blocks))
