import struct,sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 10000
b=open('/tmp/e19scanprod/sicm0001_edges_v1.bin','rb').read();ne=struct.unpack_from('<I',b,20)[0]
ins={}
for z in range(ne):
 o=96+24*z;p,c,ca=struct.unpack_from('<IIH',b,o);t=b[o+10]
 if t==0:
  ins[c]=(p,ca)
  if c>=N: break
rows=[[]]
for c in range(1,N+1):
 p,ca=ins[c];rows.append(sorted(rows[p]+[ca]))
depth=max(1,(N).bit_length());pw=max(1,(N-1).bit_length());iw=pw+13
x=0
for i in range(1,N+1):
 p,ca=ins[i];x|=(p<<13|ca)<<((i-1)*iw)
nlimbs=(N*iw+63)//64;limbs=[(x>>(64*i))&((1<<64)-1) for i in range(nlimbs)]
def lst(xs,per=8):
 return '\n'.join('    '+', '.join(hex(v) for v in xs[i:i+per])+(',' if i+per<len(xs) else '') for i in range(0,len(xs),per))
spots=[]
for i in sorted(set([1,N//2,N])):
 xs=rows[i];spots.append(f'theorem row_spot_{i} : lookup [] {i} {depth} memoRows = [{",".join(hex(x) for x in xs)}] := by\n  decide +kernel')
src=f'''import E19m.TerminalCompute

namespace MemoizedRowBuildPackedProto
set_option maxRecDepth 1000000

open E19Atomic E19Sat

def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedNat x ys

inductive Store where
  | empty
  | leaf (rows : List Nat)
  | node (zero one : Store)

def insertStore : Nat → Nat → List Nat → Store → Store
  | 0, _, rows, _ => Store.leaf rows
  | d+1, idx, rows, Store.empty =>
    if (idx >>> d) &&& 1 = 0 then
      Store.node (insertStore d idx rows Store.empty) Store.empty
    else
      Store.node Store.empty (insertStore d idx rows Store.empty)
  | d+1, idx, rows, Store.leaf _ =>
    if (idx >>> d) &&& 1 = 0 then
      Store.node (insertStore d idx rows Store.empty) Store.empty
    else
      Store.node Store.empty (insertStore d idx rows Store.empty)
  | d+1, idx, rows, Store.node z o =>
    if (idx >>> d) &&& 1 = 0 then
      Store.node (insertStore d idx rows z) o
    else
      Store.node z (insertStore d idx rows o)

def lookup (default : List Nat) (idx : Nat) : Nat → Store → List Nat
  | 0, Store.leaf rows => rows
  | 0, _ => default
  | d+1, Store.node z o =>
    if (idx >>> d) &&& 1 = 0 then lookup default idx d z else lookup default idx d o
  | d+1, _ => default

def buildStep (dep : Nat) (st : Store) (child parent cand : Nat) : Store :=
  insertStore dep child (insertSortedNat cand (lookup [] parent dep st)) st

def bitAt (xs : List Nat) (pos width : Nat) : Nat :=
  let li := pos >>> 6
  let off := pos &&& 63
  let lo := (xs.getD li 0) >>> off
  let hi := if off + width ≤ 64 then 0 else (xs.getD (li+1) 0) <<< (64-off)
  (lo ||| hi) &&& (2^width - 1)

def parentWidth : Nat := {pw}
def instrWidth : Nat := {iw}
def instrCount : Nat := {N}

set_option maxRecDepth 1000000 in
def instrBitLimbs : List Nat := [
{lst(limbs)}]

def instrWord (i : Nat) : Nat := bitAt instrBitLimbs (i*instrWidth) instrWidth

def buildAt (dep : Nat) (st : Store) (i : Nat) : Store :=
  let w := instrWord i
  buildStep dep st (i+1) (w >>> 13) (w &&& 8191)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
def memoRows : Store := (List.range instrCount).foldl (buildAt {depth}) Store.empty

{chr(10).join(spots)}

theorem count_valid_spot : (lookup [] {N} {depth} memoRows).length = {len(rows[N])} := by
  decide +kernel

end MemoizedRowBuildPackedProto
'''
out=f'/tmp/MemoizedRowBuildPacked{N}Proto.lean';open(out,'w').write(src);print(out,len(src),'depth',depth,'pw',pw,'limbs',len(limbs))
