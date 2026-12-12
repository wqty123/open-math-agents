import importlib.util,sys
ci=int(sys.argv[1])
spec=importlib.util.spec_from_file_location('v','/home/ubuntu/workproof/proofcert_v2_af3ff075/verify_proofcert_v2_full.py')
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
br=v.BR(open(f'/home/ubuntu/proofcertv2/core{ci}.satbin','rb').read())
nn=br.get(32);cbits=br.get(8);np=br.get(16);ib=br.get(8)
permstuples=[v.perm_unrank(br.get(33)) for _ in range(np)]
def pack5(p):return sum(x<<(5*i) for i,x in enumerate(p))
qperms=[pack5(tuple(range(13)))]+[pack5(p) for p in permstuples]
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
  p=permstuples[pid]
  ct=tuple(sorted(v.pos[ci][v.image(v.cand[ci][x],p)] for x in child))
  wit[(tup,a)]=(pid+1,ct)  # +1 because QPERMS prepends identity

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
  direct=any(tuple(sorted(tup+(a,))) in nodeSet for a in grp)
  rep=grp[0]
  if direct:
   out.append((v.cand[ci][rep],0,(), 'direct',grp))
  else:
   if (tup,rep) not in wit:raise RuntimeError(('missing',tup,rep,grp))
   pid,ct=wit[(tup,rep)]
   out.append((v.cand[ci][rep],pid,ct,'wit',grp))
 return out

allgroups={t:groups_for(t) for t in nodes}
def keynum(t):
    out=0
    for a in reversed(t):out=(a+1)+256*out
    # above matches repeated little-endian recursion only when iterated correctly; compute directly below
    out=0
    for a in reversed(t):
        pass
    return sum((a+1)*256**i for i,a in enumerate(t))
catnodes=sorted(nodes,key=keynum)
print('core',ci,'nodes',len(nodes),'groups',sum(len(x) for x in allgroups.values()),'direct',sum(sum(1 for y in x if y[3]=='direct') for x in allgroups.values()),'wit',sum(sum(1 for y in x if y[3]=='wit') for x in allgroups.values()),'members',sum(sum(len(y[4]) for y in x) for x in allgroups.values()),'perms',len(qperms))

def fmt_list(xs):return '['+', '.join(str(x) for x in xs)+']'
up=f'CORE{ci}';cand=f'CAND{ci}';kt=f'KT{ci}';mem=f'MEM{ci}';terms=f'TERMS{ci}';root=f'root{ci}_ok';candok=f'cand{ci}_ok'
lines=[]
lines += ['import E19m.E2EQ',f'import E19m.Core{ci}E2E','import E19m.Mem','']
lines += ['open E19Sat E19E2E E19E2EQ E19Mem E19SatQ','','set_option maxRecDepth 100000','']
lines.append(f'def QPERMS{ci} : List ℕ := {fmt_list(qperms)}')
lines.append('')
lines.append(f'def QNODES{ci} : List (List ℕ × List QW) := [')
for i,t in enumerate(catnodes):
 gs=[]
 for rep,pid,ct,kind,grp in allgroups[t]:
  gs.append(f'({rep}, {pid}, {fmt_list(list(ct))})')
 comma=',' if i+1<len(catnodes) else ''
 lines.append(f'  ({fmt_list(list(t))}, [{", ".join(gs)}]){comma}')
lines += [']','']
lines.append(f'theorem qperms{ci}_ok : QPERMS{ci}.all (E19AtomicMask.permOK 13) = true := by decide +kernel')
lines.append(f'theorem qkt{ci}_ok : {kt}.toList = QNODES{ci}.map (fun nw => key nw.1) := by decide +kernel')
lines.append(f'theorem qn{ci}_ok : QNODES{ci}.all (fun nw => nw.1.all (· < 255)) = true := by decide +kernel')
lines.append(f'theorem qmem{ci}_ok : ∀ t, {mem} t = true → ∃ gs, (t, gs) ∈ QNODES{ci} :=')
lines.append(f'  memK_sound qkt{ci}_ok qn{ci}_ok')
lines.append(f'theorem qsat{ci}_ok : satQOK {up} {cand} QPERMS{ci} {mem} QNODES{ci} = true := by decide +kernel')
lines.append(f'theorem qterm{ci}_ok : termOK {up} {cand} (QNODES{ci}.map Prod.fst) {terms} = true := by decide +kernel')
lines.append('')
lines.append(f'theorem core{ci}Q_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)')
lines.append('    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)')
lines.append('    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)')
lines.append('    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)')
lines.append('    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)')
lines.append(f'    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf {up} {cand} []) ⊆ H.filter (fun A => 3 ≤ A.card)) :')
lines.append('    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=')
lines.append(f'  e2eQ qsat{ci}_ok cand{ci}_ok qperms{ci}_ok qmem{ci}_ok root{ci}_ok qterm{ci}_ok H hsize hlinear hle5 hcost hsupp hcore')
lines += ['',f'#print axioms core{ci}Q_colorable']
out=f'/home/ubuntu/workproof/mathlib_bridge_3e033b01/mathlib_bridge/E19m/Core{ci}QE2E.lean'
open(out,'w').write('\n'.join(lines)+'\n')
print('written',out,len(lines),'lines')
