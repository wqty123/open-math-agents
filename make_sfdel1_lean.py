import struct
raw=open('/home/ubuntu/sfdel1_small_factors.bin','rb').read()
cnt=struct.unpack('<I',raw[5:9])[0];p=9;rows=[]
for ri in range(cnt):
 n,k=raw[p],raw[p+1];p+=2
 nbts=(n*(n-1)//2+7)//8
 adj=int.from_bytes(raw[p:p+nbts],'little');p+=nbts
 nb=(n+7)//8;dels=[]
 for v in range(n):
  ms=[]
  for q in range(k-1):ms.append(int.from_bytes(raw[p:p+nb],'little'));p+=nb
  dels.append(ms)
 rows.append((n,k,adj,dels))
assert p==len(raw)

def lol(xss):
 return '['+','.join('['+','.join(str(x) for x in xs)+']' for xs in xss)+']'
lines=[]
lines.append('set_option maxRecDepth 1000000')
lines.append('')
lines.append('structure SfRow where')
lines.append('  n : Nat')
lines.append('  k : Nat')
lines.append('  adj : Nat')
lines.append('  witnesses : List (List Nat)')
lines.append('')
lines.append('def pairIndex (i j : Nat) : Nat := j * (j - 1) / 2 + i')
lines.append('')
lines.append('def arithBit (x i : Nat) : Bool := (x / (2 ^ i)) % 2 == 1')
lines.append('')
lines.append('def countBits (n mask : Nat) : Nat :=')
lines.append('  (List.range n).foldl (fun acc i => if arithBit mask i then acc + 1 else acc) 0')
lines.append('')
lines.append('def unionMasks (ms : List Nat) : Nat := ms.sum')
lines.append('')
lines.append('def disjointMasks (n x y : Nat) : Bool :=')
lines.append('  (List.range n).all fun i => !(arithBit x i && arithBit y i)')
lines.append('')
lines.append('def pairwiseDisjoint : List Nat → Bool')
lines.append('  | [] => true')
lines.append('  | x :: xs => xs.all (fun y => disjointMasks 64 x y) && pairwiseDisjoint xs')
lines.append('')
lines.append('def isClique (n adj mask : Nat) : Bool :=')
lines.append('  (List.range n).all fun j =>')
lines.append('    (List.range j).all fun i =>')
lines.append('      !(arithBit mask i && arithBit mask j) || arithBit adj (pairIndex i j)')
lines.append('')
lines.append('def fullMinus (n v : Nat) : Nat :=')
lines.append('  (2 ^ n) - 1 - (2 ^ v)')
lines.append('')
lines.append('def validDeletion (n k adj v : Nat) (ms : List Nat) : Bool :=')
lines.append('  ms.length == k - 1 &&')
lines.append('  pairwiseDisjoint ms &&')
lines.append('  unionMasks ms == fullMinus n v &&')
lines.append('  ms.all fun m => Nat.ble 2 (countBits n m) && isClique n adj m')
lines.append('')
lines.append('def validRow (r : SfRow) : Bool :=')
lines.append('  r.witnesses.length == r.n &&')
lines.append('  (r.witnesses.zip (List.range r.n)).all fun (ms,v) => validDeletion r.n r.k r.adj v ms')
lines.append('')
lines.append('def sfRows : List SfRow := [')
for idx,(n,k,adj,dels) in enumerate(rows):
 ww='['+','.join('['+','.join(str(x) for x in ms)+']' for ms in dels)+']'
 comma=',' if idx+1<len(rows) else ''
 lines.append(f'  {{ n := {n}, k := {k}, adj := {adj}, witnesses := {ww} }}{comma}')
lines.append(']')
lines.append('')
lines.append('def allSfRowsValid : Bool := sfRows.all validRow')
lines.append('')
lines.append('theorem sfDel1_valid : allSfRowsValid = true := by decide')
lines.append('')
lines.append(f'-- rows {cnt}')
open('/home/ubuntu/SFDel1KernelProto.lean','w').write('\n'.join(lines)+'\n')
print('written rows',cnt,'lines',len(lines))
