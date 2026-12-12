import SIUnionRowsStepInterface

/-!
Aligned-witness bridge for SPEC-v2 scan streams.

The production bitplane checker should not execute the recursive stream consumer.
It validates one independent witness slot per candidate.  This file proves that the
aligned checker implies the exact recursive checker after compressing away skipped
and terminal slots.
-/

namespace E19ScanStreamAlignedBridge

open Finset E19Atomic E19AtomicMask E19Sat
open SizeInterMaximality E19SISatStepInterface
open E19SIUnionRowsStepInterface

def terminalBranchOK (bs : List Nat) (b : Nat) : Bool :=
  E19ValidBlocksBitsReflection.validBlocksBits (b :: bs) && decide (22 ≤ costL (b :: bs))

def alignedScanWitnessOK (perms : List Nat) (mem : List Nat → Bool) (bs : List Nat)
    (quickScan : List Nat → (Nat × Nat) → Bool)
    (cs : List (Nat × Nat)) (aw : List Nat) : Bool :=
  decide (aw.length = cs.length) &&
    (cs.zip aw).all fun cw =>
      if quickScan bs cw.1 then
        if costL bs + cw.1.2 ≤ 21 then
          attemptOKDerived perms mem bs cw.1.1 cw.2
        else terminalBranchOK bs cw.1.1
      else true

def compressAlignedWitnesses (bs : List Nat)
    (quickScan : List Nat → (Nat × Nat) → Bool)
    (cs : List (Nat × Nat)) (aw : List Nat) : List Nat :=
  (cs.zip aw).filterMap fun cw =>
    if quickScan bs cw.1 && decide (costL bs + cw.1.2 ≤ 21) then some cw.2 else none

theorem zip_cons_cons {α β : Type} (c : α) (cs : List α) (w : β) (ws : List β) :
    (c :: cs).zip (w :: ws) = (c,w) :: cs.zip ws := rfl

theorem compressAlignedWitnesses_cons_internal (bs : List Nat)
    (quickScan : List Nat → (Nat × Nat) → Bool)
    (c : Nat × Nat) (cs : List (Nat × Nat)) (w : Nat) (aw : List Nat)
    (hq : quickScan bs c = true) (hc : costL bs + c.2 ≤ 21) :
    compressAlignedWitnesses bs quickScan (c :: cs) (w :: aw) =
      w :: compressAlignedWitnesses bs quickScan cs aw := by
  simp [compressAlignedWitnesses, hq, hc]

theorem compressAlignedWitnesses_cons_skip (bs : List Nat)
    (quickScan : List Nat → (Nat × Nat) → Bool)
    (c : Nat × Nat) (cs : List (Nat × Nat)) (w : Nat) (aw : List Nat)
    (hskip : ¬ (quickScan bs c = true ∧ costL bs + c.2 ≤ 21)) :
    compressAlignedWitnesses bs quickScan (c :: cs) (w :: aw) =
      compressAlignedWitnesses bs quickScan cs aw := by
  simp [compressAlignedWitnesses]
  by_cases hq : quickScan bs c = true
  · by_cases hc : costL bs + c.2 ≤ 21
    · exact False.elim (hskip ⟨hq, hc⟩)
    · simp [hq, hc]
  · simp [hq]

theorem checkNodeScanStream2_of_alignedScanWitnessOK
    {perms : List Nat} {mem : List Nat → Bool} {bs : List Nat}
    {quickScan : List Nat → (Nat × Nat) → Bool} :
    ∀ (cs : List (Nat × Nat)) (aw : List Nat),
      alignedScanWitnessOK perms mem bs quickScan cs aw = true →
      checkNodeScanStream2 perms mem bs quickScan cs
        (compressAlignedWitnesses bs quickScan cs aw) = true := by
  intro cs
  induction cs with
  | nil =>
      intro aw h
      unfold alignedScanWitnessOK at h
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      cases aw
      · rfl
      · simp at h
  | cons c cs ih =>
      intro aw h
      unfold alignedScanWitnessOK at h
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      cases aw with
      | nil => simp at h
      | cons w aw' =>
          have hlen : aw'.length = cs.length := by
            simpa using h.1
          have hzall := (List.all_eq_true.mp h.2)
          have hhead : (if quickScan bs c then
              if costL bs + c.2 ≤ 21 then
                attemptOKDerived perms mem bs c.1 w
              else terminalBranchOK bs c.1
            else true) = true := by
            exact hzall (c,w) (by rw [zip_cons_cons]; exact List.mem_cons_self)
          have htailzip : (cs.zip aw').all (fun cw =>
              if quickScan bs cw.1 then
                if costL bs + cw.1.2 ≤ 21 then
                  attemptOKDerived perms mem bs cw.1.1 cw.2
                else terminalBranchOK bs cw.1.1
              else true) = true := by
            apply List.all_eq_true.mpr
            intro cw hcw
            exact hzall cw (by rw [zip_cons_cons]; exact List.mem_cons.mpr (Or.inr hcw))
          have htail : alignedScanWitnessOK perms mem bs quickScan cs aw' = true := by
            unfold alignedScanWitnessOK
            rw [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hlen, htailzip⟩
          by_cases hq : quickScan bs c = true
          · by_cases hc : costL bs + c.2 ≤ 21
            · have hheadI : attemptOKDerived perms mem bs c.1 w = true := by
                simpa [hq, hc] using hhead
              rw [compressAlignedWitnesses_cons_internal bs quickScan c cs w aw' hq hc]
              unfold checkNodeScanStream2
              rw [if_pos hq, if_pos hc]
              simp [hheadI, ih aw' htail]
            · have hheadT0 : terminalBranchOK bs c.1 = true := by
                simpa [hq, hc] using hhead
              have hskip : ¬ (quickScan bs c = true ∧ costL bs + c.2 ≤ 21) := by
                intro hh
                exact hc hh.2
              rw [compressAlignedWitnesses_cons_skip bs quickScan c cs w aw' hskip]
              unfold checkNodeScanStream2
              rw [if_pos hq, if_neg hc]
              unfold terminalBranchOK at hheadT0
              simp [hheadT0, ih aw' htail]
          · have hskip : ¬ (quickScan bs c = true ∧ costL bs + c.2 ≤ 21) := by
              intro hh
              exact hq hh.1
            rw [compressAlignedWitnesses_cons_skip bs quickScan c cs w aw' hskip]
            unfold checkNodeScanStream2
            rw [if_neg hq]
            exact ih aw' htail

#print axioms checkNodeScanStream2_of_alignedScanWitnessOK



/-- Unsorted child rows before the canonicalizing sort in SPEC v2. -/
def deriveChildRowsUnsorted (perms : List Nat) (bs : List Nat) (b pid : Nat) : List Nat :=
  (b :: bs).map (applyMaskPos 13 (perms.getD pid 0))

theorem deriveChildRows_eq_sort_unsorted (perms : List Nat) (bs : List Nat) (b pid : Nat) :
    deriveChildRows perms bs b pid = sortNatList (deriveChildRowsUnsorted perms bs b pid) := rfl

/-- Concrete unordered rows-catalog membership oracle.  Catalog rows themselves may be
canonical sorted lists, but membership is deliberately order-insensitive because all
semantic consumers erase order through `toFinset`. -/
def memRowsCatalog (catalog : List (List Nat)) (rows : List Nat) : Bool :=
  catalog.any fun cat => setEqB cat rows

theorem setEqB_of_toFinset_eq {xs ys : List Nat} (h : xs.toFinset = ys.toFinset) :
    setEqB xs ys = true := by
  simp only [setEqB, Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro x hx
    apply List.contains_iff_mem.mpr
    have hs := congrArg (fun s : Finset Nat => x ∈ s) h
    simpa [List.mem_toFinset, hx] using hs
  · intro y hy
    apply List.contains_iff_mem.mpr
    have hs := congrArg (fun s : Finset Nat => y ∈ s) h
    simpa [List.mem_toFinset, hy] using hs.symm

theorem setEqB_sortNatList_iff (xs ys : List Nat) :
    setEqB ys (sortNatList xs) = true ↔ setEqB ys xs = true := by
  constructor
  · intro h
    apply setEqB_of_toFinset_eq
    rw [setEqB_toFinset h, toFinset_sortNatList]
  · intro h
    apply setEqB_of_toFinset_eq
    rw [setEqB_toFinset h, ← toFinset_sortNatList]

theorem memRowsCatalog_sortNatList_iff (catalog : List (List Nat)) (rows : List Nat) :
    memRowsCatalog catalog (sortNatList rows) = true ↔ memRowsCatalog catalog rows = true := by
  unfold memRowsCatalog
  constructor
  · intro h
    rcases List.any_eq_true.mp h with ⟨cat, hcat, hs⟩
    apply List.any_eq_true.mpr
    exact ⟨cat, hcat, (setEqB_sortNatList_iff rows cat).mp hs⟩
  · intro h
    rcases List.any_eq_true.mp h with ⟨cat, hcat, hs⟩
    apply List.any_eq_true.mpr
    exact ⟨cat, hcat, (setEqB_sortNatList_iff rows cat).mpr hs⟩

/-- Production witness path: validate only the unsorted permutation image.  The exact
SPEC-v2 attempt follows because the concrete catalog oracle is order-insensitive. -/
theorem attemptOKDerived_of_unsorted_memRowsCatalog
    {catalog : List (List Nat)} {perms : List Nat} (bs : List Nat) (b pid : Nat)
    (hpid : pid < perms.length)
    (hmem : memRowsCatalog catalog (deriveChildRowsUnsorted perms bs b pid) = true) :
    attemptOKDerived perms (memRowsCatalog catalog) bs b pid = true := by
  unfold attemptOKDerived
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hpid, ?_⟩
  rw [deriveChildRows_eq_sort_unsorted]
  exact (memRowsCatalog_sortNatList_iff catalog _).mpr hmem

#print axioms attemptOKDerived_of_unsorted_memRowsCatalog


/-- Rows-as-keys catalog checker with the scan predicate explicitly parameterized.
This is the production-relevant form: a plane-native scan predicate may replace the
scalar `quickScanMask`, provided it is complete for semantic scan insertion. -/
def satOKScanStreamRowsWith (candC : List (Nat × Nat)) (perms : List Nat) (mem : List Nat → Bool)
    (quickScan : List Nat → (Nat × Nat) → Bool)
    (nodes : List (List Nat × List Nat)) : Bool :=
  decide (candC = candCost (candList [])) &&
    nodes.all fun nw =>
      E19ValidBlocksBitsReflection.validBlocksBits nw.1 &&
        checkNodeScanStream2 perms mem nw.1 quickScan candC nw.2

/-- One internal scan step for the parameterized rows-as-keys catalog checker. -/
theorem sat_step_scanStreamRowsWith {candC : List (Nat × Nat)}
    {perms : List Nat} {mem : List Nat → Bool}
    {quickScan : List Nat → (Nat × Nat) → Bool}
    {nodes : List (List Nat × List Nat)}
    (hsat : satOKScanStreamRowsWith candC perms mem quickScan nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hquickcomplete : ∀ bs x,
      E19ValidBlocksBitsReflection.validBlocksBits bs = true →
      E19SIScanInsertionBridge.SIScanInsertionOK (bs.toFinset.image (decode 13)) x →
        quickScan bs (encode x, costof (popc (encode x))) = true)
    (bs : List Nat) (ws : List Nat) (hws : (bs, ws) ∈ nodes)
    (B : Finset (Fin 13))
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK (bs.toFinset.image (decode 13)) B)
    (hcost : costL bs + costof (popc (encode B)) ≤ 21) :
    ∃ rows', mem rows' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      rows'.toFinset.image (decode 13) =
        img e' (insert B (bs.toFinset.image (decode 13))) := by
  classical
  unfold satOKScanStreamRowsWith at hsat
  rw [Bool.and_eq_true] at hsat
  have hcc : candC = candCost (candList []) := of_decide_eq_true hsat.1
  have hnode := (List.all_eq_true.mp hsat.2) (bs,ws) hws
  rw [Bool.and_eq_true] at hnode
  obtain ⟨hvalid, hchk⟩ := hnode
  have hwf : wfBlocks bs = true := by
    simp only [E19ValidBlocksBitsReflection.validBlocksBits, Bool.and_eq_true] at hvalid
    exact hvalid.1.1.1
  have hqscan : quickScan bs (encode B, costof (popc (encode B))) = true :=
    hquickcomplete bs B hvalid hscan
  have hlegalbits : legalBits bs (encode B) = true :=
    legalBits_of_legal hwf hscan.2.1
  have hin : encode B ∈ candList [] := mem_candList (legalBits_core hlegalbits)
  have hinC : (encode B, costof (popc (encode B))) ∈ candC := by
    rw [hcc]
    exact List.mem_map.mpr ⟨encode B, hin, rfl⟩
  obtain ⟨pid, hatt⟩ := checkNodeScanStream2_sound candC ws hchk _ hinC hqscan hcost
  simp only [attemptOKDerived, Bool.and_eq_true, decide_eq_true_eq] at hatt
  obtain ⟨hpid, hm'⟩ := hatt
  have hp : permOK 13 (perms.getD pid 0) = true := by
    rw [List.getD_eq_getElem _ _ hpid]
    exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
  set g := posEquiv (by norm_num : 0 < 13) hp with hg
  set rows' := deriveChildRows perms bs (encode B) pid with hrows
  refine ⟨rows', hm', g, ?_⟩
  have hsorted : rows'.toFinset =
      (((encode B) :: bs).map (applyMaskPos 13 (perms.getD pid 0))).toFinset := by
    ext x
    simp [hrows, deriveChildRows, mem_sortNatList]
  calc rows'.toFinset.image (decode 13)
      = ((((encode B) :: bs).map (applyMaskPos 13 (perms.getD pid 0))).toFinset.image (decode 13)) := by
          rw [hsorted]
    _ = ((((encode B) :: bs).toFinset.image (decode 13)).image (Finset.map g.toEmbedding)) :=
          image_relabel (by norm_num : 0 < 13) hp _
    _ = img g (insert B (bs.toFinset.image (decode 13))) := by
          rw [List.toFinset_cons, image_insert, decode_encode]

#print axioms sat_step_scanStreamRowsWith


/-- Candidate-aligned rows catalog checker with parameterized scan predicate. -/
def satOKScanStreamRowsAlignedWith (candC : List (Nat × Nat)) (perms : List Nat) (mem : List Nat → Bool)
    (quickScan : List Nat → (Nat × Nat) → Bool)
    (nodes : List (List Nat × List Nat)) : Bool :=
  decide (candC = candCost (candList [])) &&
    nodes.all fun nw =>
      E19ValidBlocksBitsReflection.validBlocksBits nw.1 &&
        alignedScanWitnessOK perms mem nw.1 quickScan candC nw.2

theorem satOKScanStreamRowsWith_of_aligned {candC : List (Nat × Nat)}
    {perms : List Nat} {mem : List Nat → Bool}
    {quickScan : List Nat → (Nat × Nat) → Bool}
    {nodes : List (List Nat × List Nat)}
    (h : satOKScanStreamRowsAlignedWith candC perms mem quickScan nodes = true) :
    satOKScanStreamRowsWith candC perms mem quickScan
      (nodes.map fun nw =>
        (nw.1, compressAlignedWitnesses nw.1 quickScan candC nw.2)) = true := by
  unfold satOKScanStreamRowsAlignedWith at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold satOKScanStreamRowsWith
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h.1, ?_⟩
  apply List.all_eq_true.mpr
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨nw, hnw, rfl⟩
  have hn := (List.all_eq_true.mp h.2) nw hnw
  rw [Bool.and_eq_true] at hn
  rw [Bool.and_eq_true]
  refine ⟨hn.1, ?_⟩
  exact checkNodeScanStream2_of_alignedScanWitnessOK candC nw.2 hn.2

#print axioms satOKScanStreamRowsWith_of_aligned

/-- Rows-as-keys catalog checker whose per-node witness arrays are candidate-aligned. -/
def satOKScanStreamRowsAligned (candC : List (Nat × Nat)) (perms : List Nat) (mem : List Nat → Bool)
    (nodes : List (List Nat × List Nat)) : Bool :=
  decide (candC = candCost (candList [])) &&
    nodes.all fun nw =>
      E19ValidBlocksBitsReflection.validBlocksBits nw.1 &&
        alignedScanWitnessOK perms mem nw.1
          (fun bs bc => E19QuickScanMaskReflection.quickScanMask bs bc.1)
          candC nw.2

def streamNodesOfAligned (bs : List Nat)
    (quickScan : List Nat → (Nat × Nat) → Bool)
    (candC : List (Nat × Nat))
    (nodes : List (List Nat × List Nat)) : List (List Nat × List Nat) :=
  nodes.map fun nw => (nw.1, compressAlignedWitnesses bs quickScan candC nw.2)

theorem satOKScanStreamRows_of_aligned {candC : List (Nat × Nat)}
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List Nat)}
    (h : satOKScanStreamRowsAligned candC perms mem nodes = true) :
    satOKScanStreamRows candC perms mem
      (nodes.map fun nw =>
        (nw.1, compressAlignedWitnesses nw.1
          (fun bs bc => E19QuickScanMaskReflection.quickScanMask bs bc.1) candC nw.2)) = true := by
  unfold satOKScanStreamRowsAligned at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold satOKScanStreamRows
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h.1, ?_⟩
  apply List.all_eq_true.mpr
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨nw, hnw, rfl⟩
  have hn := (List.all_eq_true.mp h.2) nw hnw
  rw [Bool.and_eq_true] at hn
  rw [Bool.and_eq_true]
  refine ⟨hn.1, ?_⟩
  exact checkNodeScanStream2_of_alignedScanWitnessOK candC nw.2 hn.2

#print axioms satOKScanStreamRows_of_aligned



/-- Semantic base catalog induced by rows-as-keys. -/
def catalogFamilies (catalog : List (List Nat)) : Finset (Finset (Finset (Fin 13))) :=
  (catalog.map fun rows => rows.toFinset.image (decode 13)).toFinset

/-- A positive unordered rows-catalog hit is literal membership in the semantic base catalog.
This is the boundary where the untrusted membership oracle becomes a statement about `C`. -/
theorem memRowsCatalog_mem_catalogFamilies
    {catalog : List (List Nat)} {rows : List Nat}
    (h : memRowsCatalog catalog rows = true) :
    rows.toFinset.image (decode 13) ∈ catalogFamilies catalog := by
  unfold memRowsCatalog at h
  rcases List.any_eq_true.mp h with ⟨cat, hcat, hset⟩
  unfold catalogFamilies
  rw [List.mem_toFinset]
  refine List.mem_map.mpr ⟨cat, hcat, ?_⟩
  exact congrArg (fun s => s.image (decode 13)) (setEqB_toFinset hset)

#print axioms memRowsCatalog_mem_catalogFamilies

end E19ScanStreamAlignedBridge
