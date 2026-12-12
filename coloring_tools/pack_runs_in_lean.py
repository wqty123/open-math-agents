import re,sys

def pack(inp,outp):
 s=open(inp).read()
 mw=re.search(r'def width : Nat := (\d+)',s);width=int(mw.group(1)) if mw else 0
 bits=14 if width < 16384 else 15
 masklen=(1<<bits)-1
 insert='''
def unpackPlaneGo (bits : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n+1, blob, acc =>
    let mask := (1 <<< bits) - 1
    let lo := blob &&& mask
    let rest := blob >>> bits
    let hi := rest &&& mask
    unpackPlaneGo bits n (rest >>> bits) (acc ||| runPlane lo hi)

def packedPlane (bits blob count : Nat) : Nat := unpackPlaneGo bits count blob 0

'''
 if 'def packedPlane ' not in s:
  marker='def foldAndB '
  if marker not in s:raise SystemExit('fold marker missing')
  s=s.replace(marker,insert+marker,1)
 pat=re.compile(r'planesOfRuns \[((?:\(\d+,\d+\)(?:,)?)*)\]')
 cnt=0;runs=0;before=0;after=0
 def rep(m):
  nonlocal cnt,runs,before,after
  pairs=[tuple(map(int,x)) for x in re.findall(r'\((\d+),(\d+)\)',m.group(1))]
  blob=0
  for i,(lo,hi) in enumerate(pairs):blob += (lo + (hi << bits)) << (2*bits*i)
  cnt+=1;runs+=len(pairs);before+=len(m.group(0))
  if not pairs:r='0'
  else:r=f'packedPlane {bits} {hex(blob)} {len(pairs)}'
  after+=len(r)
  return r
 s2=pat.sub(rep,s)
 open(outp,'w').write(s2)
 print('width',width,'bits',bits,'exprs',cnt,'runs',runs,'before',before,'after',after,'delta',after-before,'bytes',len(s2.encode()))
if __name__=='__main__':pack(sys.argv[1],sys.argv[2])
