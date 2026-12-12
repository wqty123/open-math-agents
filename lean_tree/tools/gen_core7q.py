import importlib.util,sys
spec=importlib.util.spec_from_file_location('v','/home/ubuntu/workproof/proofcert_v2_af3ff075/verify_proofcert_v2_full.py')
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
ci=7
br=v.BR(open(f'/home/ubuntu/proofcertv2/core{ci}.satbin','rb').read())
nn=br.get(32);cbits=br.get(8);np=br.get(16);ib=br.get(8)
perms=[v.perm_unrank(br.get(33)) for _ in range(np)]
nodes=[]
def rd(t):
 nodes.append(t)
 if br.get(1):
  for _ in range(br.get(7)): rd(t+(br.get(cbits),))
rd(())
assert len(nodes)==nn,(len(nodes),nn)
nodeSet=set(nodes)
wit={}
for tup in nodes:
 if len(tup)>=5:continue
 used=set(v.cused[ci]);cost=v.ccost[ci]
 for x in tup:used|=v.cpb[ci][x];cost+=v.costof(v.csz[ci][x])
 for a in range(len(v.cand[ci])):
  if a in tup:continue
  z=v.csz[ci][a]
  if cost+v.costof(z)>23 or not used.isdisjoint(v.cpb[ci][a]):continue
  child=tuple(sorted(tup+(a,)))
  if child in nodeSet:continue
  pid=br.get(ib)
  p=perms[pid]
  ct=tuple(sorted(v.pos[ci][v.image(v.cand[ci][x],p)] for x in child))
  wit[(tup,a)]=(pid,ct)

def ins_sorted(a,t):
 out=[]
 for x in t:
  if a<=x and (not out or out[-1]!=a) and (len(out)==0 or a not in out): pass
 # simple since inputs sorted
 return tuple(sorted(t+(a,)))

def groups_for(tup):
 used=set(v.cused[ci]);cost=v.ccost[ci];sup=0
 for x in v.cores[ci]:sup|=x
 for x in tup:
  used|=v.cpb[ci][x];cost+=v.costof(v.csz[ci][x]);sup|=v.cand[ci][x]
 gd={};order=[]
 for a in range(len(v.cand[ci])):
  if a in tup:continue
  z=v.csz[ci][a]
  if cost+v.costof(z)>23 or not used.isdisjoint(v.cpb[ci][a]):continue
  B=v.cand[ci][a];key=(B&sup,(B&~sup).bit_count())
  if key not in gd:gd[key]=[];order.append(key)
  gd[key].append(a)
 out=[]
 for key in order:
  grp=gd[key]
  direct=None
  for a in grp:
   if tuple(sorted(tup+(a,))) in nodeSet:
    direct=a;break
  rep=grp[0]
  if direct is not None:
   out.append((v.cand[ci][rep],0,(), 'direct',grp,direct))
  else:
   if (tup,rep) not in wit:raise RuntimeError(('missing',tup,rep,grp))
   pid,ct=wit[(tup,rep)]
   out.append((v.cand[ci][rep],pid,ct,'wit',grp,None))
 return out

allgroups={}
for t in nodes:
 gs=groups_for(t)
 allgroups[t]=gs
 print('node',t,'groups',len(gs),'direct',sum(1 for x in gs if x[3]=='direct'),'wit',sum(1 for x in gs if x[3]=='wit'),'members',sum(len(x[4]) for x in gs))

def fmt_list(xs):return '['+', '.join(str(x) for x in xs)+']'
lines=[]
lines.append('import E19m.E2EQ')
lines.append('import E19m.Core7E2E')
lines.append('import E19m.Mem')
lines.append('')
lines.append('open E19Sat E19E2E E19E2EQ E19Mem E19SatQ')
lines.append('')
lines.append('set_option maxRecDepth 100000')
lines.append('')
lines.append('def QNODES7 : List (List ℕ × List QW) := [')
for i,t in enumerate(nodes):
 gs=[]
 for rep,pid,ct,kind,grp,direct in allgroups[t]:
  gs.append(f'({rep}, {pid + 1}, {fmt_list(list(ct))})')
 comma=',' if i+1<len(nodes) else ''
 lines.append(f'  ({fmt_list(list(t))}, [{", ".join(gs)}]){comma}')
lines.append(']')
lines.append('')
lines.append('theorem qkt7_ok : KT7.toList = QNODES7.map (fun nw => key nw.1) := by decide +kernel')
lines.append('theorem qn7_ok : QNODES7.all (fun nw => nw.1.all (· < 255)) = true := by decide +kernel')
lines.append('theorem qmem7_ok : ∀ t, MEM7 t = true → ∃ gs, (t, gs) ∈ QNODES7 :=')
lines.append('  memK_sound qkt7_ok qn7_ok')
lines.append('theorem qsat7_ok : satQOK CORE7 CAND7 PERMS7 MEM7 QNODES7 = true := by decide +kernel')
lines.append('theorem qterm7_ok : termOK CORE7 CAND7 (QNODES7.map Prod.fst) TERMS7 = true := by decide +kernel')
lines.append('')
lines.append('theorem core7Q_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)')
lines.append('    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)')
lines.append('    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)')
lines.append('    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)')
lines.append('    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)')
lines.append('    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE7 CAND7 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :')
lines.append('    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=')
lines.append('  e2eQ qsat7_ok cand7_ok perms7_ok qmem7_ok root7_ok qterm7_ok H hsize hlinear hle5 hcost hsupp hcore')
lines.append('')
lines.append('#print axioms core7Q_colorable')
open('/home/ubuntu/workproof/mathlib_bridge_3e033b01/mathlib_bridge/E19m/Core7QE2E.lean','w').write('\n'.join(lines)+'\n')
print('written',len(lines),'lines')
