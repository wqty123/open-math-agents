import sys,os,hashlib,json,re,array
sys.path.insert(0,os.path.dirname(__file__))
import gen_planes

TEMPLATE='/home/ubuntu/workproof/mathlib_bridge_3e033b01/mathlib_bridge/MiniInlineCompressedTemplate.lean'
ROWS='/tmp/target_rows_sicm0001.bin'
CERTS='/home/ubuntu/cycgen/target_color_certificates_ranked_u64.bin'
PERMS='/home/ubuntu/attachments/f652e7d7-d9e5-4fc9-88e6-37568c6ca96a/ranked_cyclic_perms_u64.bin'

def sha(path):
 h=hashlib.sha256()
 with open(path,'rb') as f:
  for b in iter(lambda:f.read(1<<20),b''):h.update(b)
 return h.hexdigest()

def parse_args(argv):
 out=argv[1]
 start=0;width=None;ordfile=None;first_import='Mathlib';allow_oversize=False;order='parent'
 i=2
 while i<len(argv):
  a=argv[i]
  if a=='--start':start=int(argv[i+1]);i+=2
  elif a=='--width':width=int(argv[i+1]);i+=2
  elif a=='--ordinals':ordfile=argv[i+1];i+=2
  elif a=='--first-import':first_import=argv[i+1];i+=2
  elif a=='--allow-oversize':allow_oversize=True;i+=1
  elif a=='--order':order=argv[i+1];i+=2
  else:raise SystemExit('unknown arg '+a)
 return out,start,width,ordfile,first_import,allow_oversize,order

def natlist(xs):return '['+','.join(str(x) for x in xs)+']'

def runs_of_plane(x,width):
 out=[];lo=None
 for i in range(width+1):
  bit=(x>>i)&1 if i<width else 0
  if bit and lo is None:lo=i
  elif not bit and lo is not None:
   out.append((lo,i));lo=None
 return out

def lit(x):return hex(x) if x else '0x0'
def rowlit(vals):return '['+','.join(lit(x) for x in vals)+']'
def runlit(x,width):
 rs=runs_of_plane(x,width)
 if not rs:return '0'
 return 'planesOfRuns ['+','.join(f'({a},{b})' for a,b in rs)+']'
def rowrun(vals,width):return '['+','.join(runlit(x,width) for x in vals)+']'

def mixlit(x,width):
 a=lit(x);b=runlit(x,width)
 return b if len(b)<len(a) else a

def rowmix(vals,width):return '['+','.join(mixlit(x,width) for x in vals)+']'

def render_compressed(planes,width,perms):
 out=[]
 out.append('namespace CycRawPlaneW')
 out.append('open BitplaneCyclicColoringCompute\n')
 out.append(f'def width : Nat := {width}')
 out.append(f'def full : Nat := {hex((1<<width)-1)}\n')
 out.append('set_option maxRecDepth 10000000 in\ndef rawBigPlanes : List (List Nat) := [')
 out.append(',\n'.join(rowmix(r,width) for r in planes[0]))
 out.append(']\n')
 ranks=planes[3]
 rankbits=[]
 for b in range(9):
  x=0
  for lane,r in enumerate(ranks):
   if (r>>b)&1:x|=1<<lane
  rankbits.append(x)
 out.append('def rankBitPlanes : List Nat := [')
 out.append(','.join(mixlit(x,width) for x in rankbits))
 out.append(']\n')
 out.append('def cyclicPermTable : List Nat := [')
 out.append(','.join(hex(x) for x in perms))
 out.append(']\n')
 out.append("""def eqRankPlane (ones : Nat) (bits : List Nat) (r : Nat) : Nat :=
  ((List.range bits.length).map fun i =>
    if r.testBit i then getN bits i else bvNot ones (getN bits i)).foldl Nat.land ones

def tableBitPlane (ones : Nat) (bits table : List Nat) (x b : Nat) : Nat :=
  foldOrB ((List.range table.length).map fun r =>
    if (((table.getD r 0) >>> (4*x+b)) &&& 1) = 1 then eqRankPlane ones bits r else 0)

def permDigitPlanes : List (List Nat) :=
  (List.range 13).map fun x =>
    (List.range 4).map fun b => tableBitPlane full rankBitPlanes cyclicPermTable x b
""")
 out.append('def transBigPlanes : List (List Nat) :=')
 out.append('  applyPermMaskPlanes rawBigPlanes (permSelectPlanes full permDigitPlanes)\n')
 out.append('def colorPlanes : List (List Nat) :=')
 out.append('  greedyColorPlanes full transBigPlanes\n')
 out.append('set_option maxRecDepth 10000000 in\nset_option maxHeartbeats 8000000 in\ntheorem planesOK : cyclicBigPlaneOKOfRaw full rawBigPlanes permDigitPlanes colorPlanes = true := by')
 out.append('  decide +kernel\n')
 out.append('end CycRawPlaneW\n')
 return '\n'.join(out)

def main(argv):
 out,start,width,ordfile,first_import,allow_oversize,ordermode=parse_args(argv)
 rows=gen_planes.read_rows(ROWS);certs=gen_planes.read_certs(CERTS);perms=gen_planes.read_perms(PERMS)
 if len(certs)!=len(rows):raise SystemExit(f'cert/row count mismatch {len(certs)} != {len(rows)}')
 if ordfile:
  ordinals=[int(x,0) for x in open(ordfile).read().replace(',', ' ').split()]
  width=len(ordinals)
 else:
  if width is None:raise SystemExit('need --width or --ordinals')
  ordinals=list(range(start,start+width))
 if width<=0:raise SystemExit('empty shard')
 if min(ordinals)<0 or max(ordinals)>=len(rows):raise SystemExit('ordinal out of range')
 for oi in ordinals:
  pi=certs[oi]&0x1ff
  if pi>=len(perms):raise SystemExit(f'perm index out of range at ordinal {oi}')
 # Lane order is semantically arbitrary; choose permutation-first or type0-parent-first compression.
 if ordermode=='parent':
  pmap=array.array('I')
  with open('/tmp/target_type0_parents_u32.bin','rb') as f:pmap.frombytes(f.read())
  ordinals=sorted(ordinals,key=lambda oi:(pmap[oi],rows[oi][2],certs[oi]&0x1ff,tuple(rows[oi][3])))
 elif ordermode=='perm':
  ordinals=sorted(ordinals,key=lambda oi:(certs[oi]&0x1ff,tuple(rows[oi][3])))
 else:raise SystemExit('unknown --order '+ordermode)
 planes=gen_planes.planes_for(rows,certs,perms,0,width,ordinals=ordinals)
 data=render_compressed(planes,width,perms)
 tpl=open(TEMPLATE).read()
 a=tpl.index('/-! width8192 data -/')
 b=tpl.index('/-! semantic instance -/',a)
 prefix=tpl[:a]
 tail=tpl[b:]
 if first_import!='Mathlib':
  prefix=prefix.replace('import Mathlib\n',f'import {first_import}\nimport Mathlib\n',1)
 gi,ordn,k,ms=rows[ordinals[0]]
 padded=ms+[0]*(11-len(ms))
 tail=re.sub(r'\(rawBigPlanes\.map fun lv => extractMask13 lv 0\) = \[[^\n]+\] := by',
            '(rawBigPlanes.map fun lv => extractMask13 lv 0) = '+natlist(padded)+' := by',tail,count=1)
 # Replace the concrete nonzero row in lane0_activeFamily_eq_row0_pure.  It is the only remaining
 # bracketed list in that theorem statement.
 pat=r'lane0_activeFamily_eq_row0_pure :\n    slotLineActiveFamily rawBigPlanes 0 =\n      \(\[[^\]]+\]\.toFinset\.image \(decode 13\)\)'
 rep='lane0_activeFamily_eq_row0_pure :\n    slotLineActiveFamily rawBigPlanes 0 =\n      ('+natlist(ms)+'.toFinset.image (decode 13))'
 tail2,nsub=re.subn(pat,rep,tail,count=1)
 if nsub!=1:raise SystemExit('row0 theorem replacement failed')
 tail=tail2
 for nm in ['lane0_semanticCompletion_properColoring','allLanes_semanticCompletion_properColoring','lane0_extract_eq']:
  tail=tail.replace('theorem '+nm+' :','set_option maxRecDepth 10000000 in\ntheorem '+nm+' :',1)
 ordtxt=','.join(map(str,ordinals))
 manifest={
  'kind':'erdos19-cyclic-coloring-leaf-rankmux-v1',
  'width':width,
  'ordinals_sha256':hashlib.sha256(ordtxt.encode()).hexdigest(),
  'target_rows_sha256':sha(ROWS),
  'ranked_certificates_sha256':sha(CERTS),
  'ranked_perms_sha256':sha(PERMS),
  'canonical_edges_v1_sha256':sha('/home/ubuntu/e19gen/sicm0001_edges_v1.bin'),
  'type0_parent_map_sha256':sha('/tmp/target_type0_parents_u32.bin'),
  'first_ordinal':ordinals[0],
  'last_ordinal':ordinals[-1],
  'contiguous':ordinals==list(range(ordinals[0],ordinals[0]+width)),
 }
 hdr='-- GENERATED COLORING LEAF; do not edit constants by hand\n'
 for k2,v in manifest.items():hdr+=f'-- manifest.{k2}: {v}\n'
 cat = """

/-- Every representative in this shard catalog has a proper coloring of its semantic
pair completion, stated in the endpoint's explicit object-set shape. -/
def shardCatalog : Finset (Finset (Finset (Fin 13))) :=
  (Finset.univ : Finset (Fin CycRawPlaneW.width)).image fun lane =>
    PlaneSlotColoringGlue.slotLineActiveFamily CycRawPlaneW.rawBigPlanes lane.val

theorem shardCatalog_properColoring :
    ∀ R ∈ shardCatalog,
      ∃ c : Finset (Fin 13) → Fin 13,
        ∀ A B : Finset (Fin 13),
          A ∈ R ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ R, ¬ z ⊆ a) →
          B ∈ R ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ R, ¬ z ⊆ a) →
          A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  intro R hR
  rw [shardCatalog, Finset.mem_image] at hR
  rcases hR with ⟨lane, _hlane, rfl⟩
  rcases CycRawPlaneW.allLanes_semanticCompletion_properColoring lane.val lane.isLt with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  intro A B hA hB hne hinter
  apply hc A
  · simpa [CompletionMaskReconstructionMin.semanticPairCompletion,
      CompletionMaskReconstructionMin.uncoveredPairLines] using hA
  · simpa [CompletionMaskReconstructionMin.semanticPairCompletion,
      CompletionMaskReconstructionMin.uncoveredPairLines] using hB
  · exact hne
  · exact hinter

/-- Exact H1/H2 coloring-conjunct adapter for any leaf-local subcatalog. -/
theorem properColoring_conjunct_of_subset
    (T : Finset (Finset (Finset (Fin 13)))) (hsub : T ⊆ shardCatalog) :
    ∀ F ∈ T, ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
      A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun e => ∀ a ∈ F, ¬ e ⊆ a) →
      B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun e => ∀ a ∈ F, ¬ e ⊆ a) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  intro F hF
  exact shardCatalog_properColoring F (hsub hF)
"""
 body=hdr+prefix+'/-! generated plane data -/\n'+data+'\n\n'+tail+cat
 if len(body.encode())>512*1024 and not allow_oversize:
  raise SystemExit(f'generated leaf exceeds 512KiB lint cap: {len(body.encode())} bytes')
 open(out,'w').write(body)
 meta=out+'.manifest.json'
 open(meta,'w').write(json.dumps({**manifest,'ordinals':ordinals},indent=2)+'\n')
 print(json.dumps({'out':out,'bytes':len(body.encode()),'width':width,'manifest':meta},indent=2))
if __name__=='__main__':main(sys.argv)
