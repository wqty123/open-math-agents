import struct
p='/tmp/e19scanprod/packed_scan_internal_nodes_cap16384_v4/shard0.swb4';b=open(p,'rb').read()
ver,sh,np,npe,ne,bw,lines=struct.unpack_from('<7I',b,12);po,mo,ro,wo,total=struct.unpack_from('<5Q',b,40)
perms=list(struct.unpack_from('<'+'Q'*npe,b,po))
B=64
ident=sum(x<<(5*i) for i,x in enumerate(range(13)))
def vals(w):return [(w>>(5*i))&31 for i in range(13)]
def packblock(ws):
 ws=ws+[ident]*(B-len(ws));aa=[vals(w) for w in ws];ps=[]
 for bit in range(5):
  x=0
  for i in range(13):
   lane=0
   for j,a in enumerate(aa):lane|=((a[i]>>bit)&1)<<j
   x|=lane<<(64*i)
  ps.append(x)
 return ps
blocks=[packblock(perms[i:i+B]) for i in range(0,len(perms),B)]
def fmt(x):return hex(x)
items=',\n  '.join('('+','.join(fmt(x) for x in q)+')' for q in blocks)
src=f'''import SIUnionRowsStepInterface

namespace BatchPermValidationProto

def planeMask : Nat := {(1<<832)-1}
def planeModulus : Nat := {1<<832}

def rotPlane (x shift : Nat) : Nat :=
  ((x >>> shift) ||| (x <<< (832-shift))) &&& planeMask

def distinctRot (p0 p1 p2 p3 p4 : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    let sh := 64 * (13-(k+1))
    let x := (p0 ^^^ rotPlane p0 sh) ||| (p1 ^^^ rotPlane p1 sh) |||
      (p2 ^^^ rotPlane p2 sh) ||| (p3 ^^^ rotPlane p3 sh) ||| (p4 ^^^ rotPlane p4 sh)
    decide (x = planeMask) && distinctRot p0 p1 p2 p3 p4 k

def blockOK (q : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let p0 := q.1; let p1 := q.2.1; let p2 := q.2.2.1; let p3 := q.2.2.2.1; let p4 := q.2.2.2.2
  decide ((p4 ||| (p3 &&& p2 &&& (p1 ||| p0))) = 0) && distinctRot p0 p1 p2 p3 p4 12

set_option maxRecDepth 1000000 in
def permPlaneBlocks : List (Nat × Nat × Nat × Nat × Nat) := [
  {items}]

set_option maxRecDepth 1000000 in
theorem all_perm_blocks_valid : permPlaneBlocks.all blockOK = true := by
  decide +kernel

end BatchPermValidationProto
'''
open('/tmp/BatchPermValidationProto.lean','w').write(src);print(len(src),'blocks',len(blocks),'perms',len(perms))
