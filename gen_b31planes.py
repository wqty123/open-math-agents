import re,sys
entries=[]
for l in open('/tmp/parent31.out'):
 m=re.match(r'^\d+ cand(\d+) typ(\d+) child(\d+) posperm([0-9a-f]+) rows',l)
 if m:entries.append((int(m.group(1)),int(m.group(3)),int(m.group(4),16)))
entries.sort()
def pos(w,i):return (w>>(5*i))&31
def invdigits(w):
 inv=[0]*13
 for i in range(13):inv[pos(w,i)]=i
 return inv

def planes(width):
 n=min(width,len(entries))
 active=(1<<n)-1
 cand=[]; sel=0; pd=[]
 for v in range(13):
  bits=0
  for lane,(c,ch,w) in enumerate(entries[:n]):
   if (c>>v)&1:bits|=1<<lane
  cand.append(bits)
 for lane,(c,ch,w) in enumerate(entries[:n]):
  if ch==15:sel|=1<<lane
 for z in range(13):
  row=[]
  for bit in range(4):
   bits=0
   for lane,(c,ch,w) in enumerate(entries[:n]):
    if (invdigits(w)[z]>>bit)&1:bits|=1<<lane
   row.append(bits)
  pd.append(row)
 return active,cand,sel,pd

def lst(xs): return '['+', '.join(hex(x) for x in xs)+']'
def nested(rows): return '['+', '.join(lst(r) for r in rows)+']'

def emit(width,path):
 active,cand,sel,pd=planes(width)
 name=f'B31RawPlane{width}'
 out=f'''import BitplaneBucket31Compute

namespace {name}

def activeMask : Nat := {hex(active)}
def candPlanes : List Nat := {lst(cand)}
def childBPlane : Nat := {hex(sel)}
def permDigitPlanes : List (List Nat) := {nested(pd)}

theorem check_sat :
    b31PlaneCheck {width} activeMask candPlanes permDigitPlanes childBPlane = activeMask := by
  decide +kernel

#print axioms check_sat

end {name}
'''
 open(path,'w').write(out)
 print(path,len(out),'activebits',active.bit_count())

emit(32,'/tmp/combinedsrc/B31RawPlane32.lean')
emit(512,'/tmp/combinedsrc/B31RawPlane512.lean')
