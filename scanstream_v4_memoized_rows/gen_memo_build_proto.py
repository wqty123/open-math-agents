import struct,sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 1000
b=open('/tmp/e19scanprod/sicm0001_edges_v1.bin','rb').read();ne=struct.unpack_from('<I',b,20)[0]
ins={}
for z in range(ne):
 o=96+24*z;p,c,ca=struct.unpack_from('<IIH',b,o);t=b[o+10]
 if t==0:
  ins[c]=(p,ca)
  if c>=N: break
rows=[[]]
missing=[]
for c in range(1,N+1):
 if c not in ins:missing.append(c);continue
 p,ca=ins[c];rows.append(sorted(rows[p]+[ca]))
if missing:print('missing',missing[:5]);sys.exit(1)
depth=max(1,(N).bit_length())
def fmtins(c):
 p,ca=ins[c];return f'({c},{p},{hex(ca)})'
items=',\n  '.join(fmtins(c) for c in range(1,N+1))
spots=[]
for i in sorted(set([1,N//2,N])):
 xs=rows[i];spots.append(f'set_option maxRecDepth 1000000 in\ntheorem row_spot_{i} : lookup [] {i} {depth} memoRows = [{",".join(hex(x) for x in xs)}] := by\n  decide +kernel')
src=f'''import E19m.TerminalCompute

namespace MemoizedRowBuildProto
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
    if (idx >>> d) % 2 = 0 then
      Store.node (insertStore d idx rows Store.empty) Store.empty
    else
      Store.node Store.empty (insertStore d idx rows Store.empty)
  | d+1, idx, rows, Store.leaf _ =>
    if (idx >>> d) % 2 = 0 then
      Store.node (insertStore d idx rows Store.empty) Store.empty
    else
      Store.node Store.empty (insertStore d idx rows Store.empty)
  | d+1, idx, rows, Store.node z o =>
    if (idx >>> d) % 2 = 0 then
      Store.node (insertStore d idx rows z) o
    else
      Store.node z (insertStore d idx rows o)

def lookup (default : List Nat) (idx : Nat) : Nat → Store → List Nat
  | 0, Store.leaf rows => rows
  | 0, _ => default
  | d+1, Store.node z o =>
    if (idx >>> d) % 2 = 0 then lookup default idx d z else lookup default idx d o
  | d+1, _ => default

def buildStep (dep : Nat) (st : Store) (x : Nat × Nat × Nat) : Store :=
  insertStore dep x.1 (insertSortedNat x.2.2 (lookup [] x.2.1 dep st)) st

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
def instructions : List (Nat × Nat × Nat) := [
  {items}]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
def memoRows : Store := instructions.foldl (buildStep {depth}) Store.empty

{chr(10).join(spots)}

set_option maxRecDepth 1000000 in
theorem count_valid_spot : (lookup [] {N} {depth} memoRows).length = {len(rows[N])} := by
  decide +kernel

end MemoizedRowBuildProto
'''
out=f'/tmp/MemoizedRowBuild{N}Proto.lean';open(out,'w').write(src);print(out,len(src),'depth',depth)
