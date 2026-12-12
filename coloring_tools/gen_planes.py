import struct,sys,os,ast,json
import numpy as np

class RowCache:
 def __init__(self,cache):
  self.gi=np.load(cache+'/gi.npy',mmap_mode='r')
  self.ord=np.load(cache+'/ord.npy',mmap_mode='r')
  self.k=np.load(cache+'/k.npy',mmap_mode='r')
  self.ms=np.load(cache+'/ms.npy',mmap_mode='r')
 def __len__(self):return len(self.gi)
 def __getitem__(self,i):
  if isinstance(i,slice):return [self[j] for j in range(*i.indices(len(self)))]
  k=int(self.k[i])
  return (int(self.gi[i]),int(self.ord[i]),k,[int(x) for x in self.ms[i,:k]])

def read_rows_slow(path='/tmp/target_rows_sicm0001.bin'):
 b=open(path,'rb').read();rows=[];p=0
 while p<len(b):
  gi,ordn=struct.unpack_from('<II',b,p);k=b[p+8];p+=10
  ms=list(struct.unpack_from('<'+'H'*k,b,p));p+=2*k
  rows.append((gi,ordn,k,ms))
 return rows

def read_rows(path='/tmp/target_rows_sicm0001.bin'):
 cache='/home/ubuntu/cycgen/target_rows_cache'
 meta=cache+'/meta.json'
 if path=='/tmp/target_rows_sicm0001.bin' and os.path.exists(meta):
  try:
   m=json.load(open(meta))
   if m.get('source_sha256')=='81f8cf938434b6634ce161a232113b8c78834463eed4d213c01170f175bacc24':
    return RowCache(cache)
  except Exception:
   pass
 return read_rows_slow(path)

def read_certs(path='/home/ubuntu/cycgen/target_color_certificates_ranked_u64.bin'):
 b=open(path,'rb').read();return struct.unpack('<'+'Q'*(len(b)//8),b)

def read_perms(path='/home/ubuntu/attachments/f652e7d7-d9e5-4fc9-88e6-37568c6ca96a/ranked_cyclic_perms_u64.bin'):
 b=open(path,'rb').read();return struct.unpack('<'+'Q'*(len(b)//8),b)

def packbits_bool(bits):
 return int.from_bytes(np.packbits(bits.astype(np.uint8),bitorder='little').tobytes(),'little')

def planes_for_slow(rows,certs,perms,start,width,ordinals=None):
 assert ordinals is not None or start+width<=len(rows)
 raw=[[0 for j in range(13)] for si in range(11)]
 colors=[[0 for j in range(4)] for si in range(11)]
 pd=[[0 for j in range(4)] for x in range(13)]
 ranks=[]
 for lane in range(width):
  ri=ordinals[lane] if ordinals is not None else start+lane
  ranks.append(certs[ri]&0x1ff)
  gi,ordn,k,ms=rows[ri]
  assert k<=11
  if len(ms)!=k or any(m>=8192 for m in ms):
   raise ValueError(f'invalid target row mask at ordinal {ri}')
  bit=1<<lane
  cw=certs[ri];pi=cw&0x1ff;pw=perms[pi]
  for si in range(11):
   m=ms[si] if si<len(ms) else 0
   for v in range(13):
    if (m>>v)&1:raw[si][v]|=bit
   c=(cw>>(9+4*si))&15 if si<len(ms) else 0
   for b in range(4):
    if (c>>b)&1:colors[si][b]|=bit
  for x in range(13):
   d=(pw>>(4*x))&15
   assert d<13
   for b in range(4):
    if (d>>b)&1:pd[x][b]|=bit
 return raw,colors,pd,ranks

def planes_for(rows,certs,perms,start,width,ordinals=None):
 assert ordinals is not None or start+width<=len(rows)
 ords=[ordinals[lane] if ordinals is not None else start+lane for lane in range(width)]
 msmat=np.zeros((width,11),dtype=np.uint16)
 cmat=np.zeros((width,11),dtype=np.uint8)
 pmat=np.zeros((width,13),dtype=np.uint8)
 ranks=[]
 for lane,ri in enumerate(ords):
  ranks.append(certs[ri]&0x1ff)
  gi,ordn,k,ms=rows[ri]
  assert k<=11
  if len(ms)!=k or any(m>=8192 for m in ms):
   raise ValueError(f'invalid target row mask at ordinal {ri}')
  cw=certs[ri];pi=cw&0x1ff;pw=perms[pi]
  msmat[lane,:len(ms)]=ms
  for si in range(len(ms)):
   cmat[lane,si]=(cw>>(9+4*si))&15
  for x in range(13):
   d=(pw>>(4*x))&15
   assert d<13
   pmat[lane,x]=d
 raw=[[packbits_bool((msmat[:,si]>>v)&1) for v in range(13)] for si in range(11)]
 colors=[[packbits_bool((cmat[:,si]>>b)&1) for b in range(4)] for si in range(11)]
 pd=[[packbits_bool((pmat[:,x]>>b)&1) for b in range(4)] for x in range(13)]
 return raw,colors,pd,ranks

def lit(x):return hex(x) if x else '0x0'
def render(name,planes,start,width):
 def row(vals):return '['+','.join(lit(x) for x in vals)+']'
 out=[]
 out.append(f'namespace CycRawPlaneW')
 out.append('open BitplaneCyclicColoringCompute\n')
 out.append(f'def width : Nat := {width}')
 out.append(f'def full : Nat := {hex((1<<width)-1)}\n')
 for nm,dat in [('rawBigPlanes',planes[0]),('colorPlanes',planes[1]),('permDigitPlanes',planes[2])]:
  out.append(f'def {nm} : List (List Nat) := [')
  out.append(',\n'.join(row(r) for r in dat))
  out.append(']\n')
 out.append('theorem planesOK : cyclicBigPlaneOKOfRaw full rawBigPlanes permDigitPlanes colorPlanes = true := by\n  decide +kernel\n')
 out.append('end CycRawPlaneW\n')
 return '\n'.join(out)

def extract_lean_list(path,name):
 s=open(path).read();tag='def '+name+' : List (List Nat) := '
 i=s.index(tag)+len(tag);d=0
 for j in range(i,len(s)):
  if s[j]=='[':d+=1
  elif s[j]==']':
   d-=1
   if d==0:return ast.literal_eval(s[i:j+1])
 raise ValueError

if __name__=='__main__':
 start=int(sys.argv[1]) if len(sys.argv)>1 else 0
 width=int(sys.argv[2]) if len(sys.argv)>2 else 512
 rows=read_rows();certs=read_certs();perms=read_perms()
 pl=planes_for(rows,certs,perms,start,width)
 if len(sys.argv)>3:
  print(render('x',pl,start,width))
 else:
  print('generated',start,width)
