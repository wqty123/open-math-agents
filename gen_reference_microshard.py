# Generate a minimal real-data reference-edge bitplane micro-shard.
exec(open('/tmp/audit_sorted_row_type2.py').read().split("rows=[")[0])
import csv
rows=[r for r in csv.DictReader(open('/tmp/sicm0001_scanchunk_index.csv')) if r['lev']=='10' and r['chunk_in_batch']=='3']
I=sum(i<<(4*i) for i in range(13));edges=[]
for r in rows:
 for q in range(int(r['edges'])):
  off=24*(int(r['edge_start'])+q);typ=D[off+10]
  pid,cid,cand=struct.unpack_from('<IIH',D,off);p=struct.unpack_from('<Q',D,off+16)[0]
  if typ==0 or p==I:continue
  src=list(state(pid))+[cand];dst=list(state(cid))
  assert len(src)==len(dst)==11
  # convert artifact 4bit positions to Lean 5bit positions
  w=sum(pos(p,i)<<(5*i) for i in range(13))
  edges.append((src,dst,w,p,pid,cid,cand))
  if len(edges)>=4:break
 if len(edges)>=4:break
L=len(edges);ones=(1<<L)-1
# tables[slot][vertex] = lane plane
def lineplanes(which):
 out=[]
 for slot in range(11):
  row=[]
  for v in range(13):
   z=0
   for ln,e in enumerate(edges):
    if (e[which][slot]>>v)&1:z|=1<<ln
   row.append(z)
  out.append(row)
 return out
inpT=lineplanes(0);outT=lineplanes(1)
peqT=[]
for x in range(13):
 row=[]
 for y in range(13):
  z=0
  for ln,e in enumerate(edges):
   if pos(e[3],x)==y:z|=1<<ln
  row.append(z)
 peqT.append(row)
def fmtT(T):
 return '['+',\n  '.join('['+','.join(map(str,r))+']' for r in T)+']'
def fmtw(w):return hex(w)
text=[]
text.append('import E19m.ReferenceLaneCoverageBridge')
text.append('import E19m.ReferenceCertCore')
text.append('import Mathlib.Tactic.FinCases')
text.append('')
text.append('namespace E19ReferenceMicroShard001')
text.append('')
text.append('open E19Atomic E19AtomicMask E19PlaneGeometry E19PlanePermutationBridge')
text.append('open E19PlaneCoverageReflection E19UnorderedFamilyImageBridge E19SIScanStepInterface E19ReferenceLaneCoverageBridge')
text.append('')
text.append(f'def ones : Nat := {ones}')
text.append('def inpTable : List (List Nat) := '+fmtT(inpT))
text.append('def outTable : List (List Nat) := '+fmtT(outT))
text.append('def peqTable : List (List Nat) := '+fmtT(peqT))
text.append('')
text.append('def inp (i : Fin 11) (x : Fin 13) : Nat := (inpTable.getD i.val []).getD x.val 0')
text.append('def out (i : Fin 11) (x : Fin 13) : Nat := (outTable.getD i.val []).getD x.val 0')
text.append('def peq (x y : Fin 13) : Nat := (peqTable.getD x.val []).getD y.val 0')
text.append('')
for k,e in enumerate(edges):
 text.append(f'def w{k} : Nat := {fmtw(e[2])}')
 text.append(f'theorem hw{k} : permOK 13 w{k} = true := by decide')
 text.append(f'noncomputable def e{k} : Fin 13 ≃ Fin 13 := posEquiv (by decide : 0 < 13) hw{k}')
text.append('')
text.append('theorem hfwd_full (i : Fin 11) :')
text.append('    coveredByPlane ones (mappedLines inp peq i) out = ones := by')
text.append('  fin_cases i <;> rfl')
text.append('')
text.append('theorem hbwd_full (j : Fin 11) :')
text.append('    coveredByPlane ones (out j) (mappedLines inp peq) = ones := by')
text.append('  fin_cases j <;> rfl')
text.append('')
text.append('theorem hones0 : ones.testBit 0 = true := by decide')
text.append('theorem hpermplanes0 : PermPlanesAt peq 0 e0 := by')
text.append('  intro x y')
text.append('  fin_cases x <;> fin_cases y <;> decide')
text.append('')
text.append('theorem lane0_reference_exact :')
text.append('    familyAt out 0 = E19UnorderedFamilyImageBridge.img e0 (familyAt inp 0) := by')
text.append('  apply reference_family_eq_of_coverage_planes inp out peq ones 0 hones0 e0 hpermplanes0')
text.append('  · intro i')
text.append('    rw [hfwd_full i]')
text.append('    exact hones0')
text.append('  · intro j')
text.append('    rw [hbwd_full j]')
text.append('    exact hones0')
text.append('')
text.append('def Certified0 (F : Finset (Finset (Fin 13))) : Prop := F = familyAt out 0')
text.append('')
text.append('theorem lane0_scan_pass_to_certOrbit :')
text.append('    CertOrbitStream Certified0 (familyAt inp 0) := by')
text.append('  refine ⟨familyAt out 0, rfl, e0, ?_⟩')
text.append('  change familyAt out 0 = E19UnorderedFamilyImageBridge.img e0 (familyAt inp 0)')
text.append('  exact lane0_reference_exact')
text.append('')
text.append('')
text.append('#print axioms lane0_scan_pass_to_certOrbit')
text.append('')
text.append('end E19ReferenceMicroShard001')
open('/home/ubuntu/repos/oma-r2h2/.oma/formal-conjectures/E19m/ReferenceMicroShard001.lean','w').write('\n'.join(text))
print('edges',[(e[4],e[5],e[6],hex(e[3]),hex(e[2])) for e in edges])
print('wrote')
