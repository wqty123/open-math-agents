import random,sys
W=int(sys.argv[1]);B=64;bits=6
random.seed(1)
table=[random.randrange(8192) for _ in range(B)]
idx=[(i*17+(i//7)+3)%B for i in range(W)]
planes=[]
for b in range(bits):
    x=0
    for i,v in enumerate(idx):
        if (v>>b)&1:x|=1<<i
    planes.append(x)
expected=[]
for ob in range(13):
    x=0
    for i,v in enumerate(idx):
        if (table[v]>>ob)&1:x|=1<<i
    expected.append(x)
def hx(x):return '0x%x'%x
checksum=sum(table[v] for v in idx)
pre='''import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace MuxBench
def bn (full x : Nat) : Nat := full ^^^ x
def evens : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: _y :: xs => x :: evens xs
def odds : List Nat → List Nat
  | [] => []
  | [_x] => []
  | _x :: y :: xs => y :: odds xs
def muxBitTree (full bit : Nat) : List Nat → List Nat → Nat
  | table, [] => if (table.getD 0 0).testBit bit then full else 0
  | table, b :: bs =>
      ((bn full b) &&& muxBitTree full bit (evens table) bs) |||
      (b &&& muxBitTree full bit (odds table) bs)
def muxTablePlanes (full outbits : Nat) (table idxbits : List Nat) : List Nat :=
  (List.range outbits).map fun ob => muxBitTree full ob table idxbits
def laneIndex (idxbits : List Nat) (lane : Nat) : Nat :=
  (List.range idxbits.length).foldl (fun acc b => acc + (if (idxbits.getD b 0).testBit lane then 1 <<< b else 0)) 0
def positionalChecksum (width : Nat) (table idxbits : List Nat) : Nat :=
  (List.range width).foldl (fun acc lane => acc + table.getD (laneIndex idxbits lane) 0) 0
'''
pre+=f'def width : Nat := {W}\ndef full : Nat := (1 <<< width) - 1\n'
pre+='def table : List Nat := ['+','.join(map(str,table))+']\n'
pre+='def idxbits : List Nat := ['+','.join(hx(x) for x in planes)+']\n'
pre+='def expectedPlanes : List Nat := ['+','.join(hx(x) for x in expected)+']\n'
mux=pre+'theorem mux_ok : muxTablePlanes full 13 table idxbits = expectedPlanes := by decide\nend MuxBench\n'
pos=pre+f'theorem positional_ok : positionalChecksum width table idxbits = {checksum} := by decide\nend MuxBench\n'
base=pre+'theorem base_ok : width = width := by rfl\nend MuxBench\n'
open(f'/tmp/Mux{W}Only.lean','w').write(mux)
open(f'/tmp/Pos{W}Only.lean','w').write(pos)
open(f'/tmp/Base{W}Only.lean','w').write(base)
print(W,len(mux),checksum)
