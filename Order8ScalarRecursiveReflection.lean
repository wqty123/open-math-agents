import Order8ScalarSemanticInstance

/-!
# Scalar recursive exact-cover reflection for order 8

This file mechanically adapts the bitmask-tree reflection to the scalar-only exact-cover
framework.  It reuses the finite edge/candidate reflection lemmas from the packed order-8
semantic instance, but the exact-cover arithmetic semantics and viability are scalar only.
-/

namespace Order8ScalarRecursiveReflection

open Order8BitDFS ScalarExactCoverReflection Order8ScalarSemanticReflection Order8SemanticReflection

/-- Currently uncovered semantic edges. -/
def scalarUncoveredEdges (st : State (Fin 23)) : Finset (Fin 23) :=
  Finset.univ.filter fun e => e ∉ st.covered

/-- Least currently uncovered edge. -/
noncomputable def chooseScalarLeastUncovered (st : State (Fin 23)) : Option (Fin 23) := by
  classical
  exact if h : (scalarUncoveredEdges st).Nonempty then
    some ((scalarUncoveredEdges st).min' h)
  else none

theorem chooseScalarLeastUncovered_sound : ChooseOracle chooseScalarLeastUncovered := by
  constructor
  · intro st e he
    classical
    unfold chooseScalarLeastUncovered at he
    by_cases hne : (scalarUncoveredEdges st).Nonempty
    · rw [dif_pos hne] at he
      have hmem : e ∈ scalarUncoveredEdges st := by
        have hmin : (scalarUncoveredEdges st).min' hne = e := Option.some.inj he
        rw [← hmin]
        exact Finset.min'_mem _ _
      exact (Finset.mem_filter.mp hmem).2
    · rw [dif_neg hne] at he
      cases he
  · intro st hnone
    classical
    unfold chooseScalarLeastUncovered at hnone
    by_cases hne : (scalarUncoveredEdges st).Nonempty
    · rw [dif_pos hne] at hnone
      cases hnone
    · rw [dif_neg hne] at hnone
      apply Finset.eq_univ_of_forall
      intro e
      by_contra henot
      have hmem : e ∈ scalarUncoveredEdges st := by
        simp [scalarUncoveredEdges, henot]
      exact hne ⟨e,hmem⟩

/-- Scalar executable bitmask state. -/
structure ScalarBitState where
  cov : Nat
  sh : Nat

/-- Reflection of a scalar executable bitmask state. -/
def reflectScalarBitState (st : ScalarBitState) : State (Fin 23) :=
  { covered := edgeSetOfMask st.cov
    weightAcc := st.sh }

theorem chooseScalarLeastUncovered_reflect_eq_ctz (st : ScalarBitState)
    (hlt : ctz23 (fullEdges ^^^ st.cov) < 23) :
    chooseScalarLeastUncovered (reflectScalarBitState st) =
      some ⟨ctz23 (fullEdges ^^^ st.cov), hlt⟩ := by
  let missing := fullEdges ^^^ st.cov
  let r := ctz23 missing
  have hrctz : ctz23 (fullEdges ^^^ st.cov) = r := rfl
  have hmissr : missing.testBit r = true := by
    have h := (ctz23_bit_of_lt missing (by simpa [r] using hlt)).1
    simpa [r] using h
  have hcovrfalse : st.cov.testBit r = false := by
    have hx := fullEdges_xor_testBit_of_lt st.cov r (by simpa [r] using hlt)
    have hx' : missing.testBit r = !(st.cov.testBit r) := by
      simpa [missing] using hx
    rw [hmissr] at hx'
    cases hcb : st.cov.testBit r
    · rfl
    · rw [hcb] at hx'
      simp at hx'
  let e0 : Fin 23 := ⟨r, by simpa [r] using hlt⟩
  have he0uncovered : e0 ∈ scalarUncoveredEdges (reflectScalarBitState st) := by
    change e0 ∈ Finset.univ.filter (fun e => e ∉ (reflectScalarBitState st).covered)
    rw [Finset.mem_filter]
    constructor
    · exact Finset.mem_univ e0
    · intro hcovmem
      have hbittrue : st.cov.testBit e0.val = true :=
        (mem_edgeSetOfMask st.cov e0).mp hcovmem
      rw [hbittrue] at hcovrfalse
      simp at hcovrfalse
  have hnonempty : (scalarUncoveredEdges (reflectScalarBitState st)).Nonempty := ⟨e0,he0uncovered⟩
  have hmin : (scalarUncoveredEdges (reflectScalarBitState st)).min' hnonempty = e0 := by
    rw [Finset.min'_eq_iff]
    constructor
    · exact he0uncovered
    · intro e he
      have he' : e ∈ Finset.univ.filter (fun x => x ∉ (reflectScalarBitState st).covered) := by
        simpa [scalarUncoveredEdges] using he
      have henotcov : e ∉ (reflectScalarBitState st).covered :=
        (Finset.mem_filter.mp he').2
      have hcovefalse : st.cov.testBit e.val = false := by
        cases hcb : st.cov.testBit e.val
        · rfl
        · have hmem : e ∈ (reflectScalarBitState st).covered :=
            (mem_edgeSetOfMask st.cov e).mpr hcb
          exact False.elim (henotcov hmem)
      have hmisse : missing.testBit e.val = true := by
        have hx := fullEdges_xor_testBit_of_lt st.cov e.val e.isLt
        have hx' : missing.testBit e.val = !(st.cov.testBit e.val) := by
          simpa [missing] using hx
        rw [hcovefalse] at hx'
        exact hx'
      by_contra hnotle
      have hltval : e.val < r := by
        exact Nat.lt_of_not_ge hnotle
      have hclear : missing.testBit e.val = false := by
        have hminpart := (ctz23_bit_of_lt missing (by simpa [r] using hlt)).2
        exact hminpart e.val (by simpa [r] using hltval)
      rw [hmisse] at hclear
      simp at hclear
  unfold chooseScalarLeastUncovered
  rw [dif_pos hnonempty]
  exact congrArg some hmin

#print axioms chooseScalarLeastUncovered_reflect_eq_ctz

/-- For a coverage mask bounded by the 23 edge bits, equality with `fullEdges` is exactly
semantic full coverage. -/
theorem cov_eq_fullEdges_iff_reflect_covered_univ (st : ScalarBitState)
    (hbound : st.cov ≤ fullEdges) :
    st.cov = fullEdges ↔ (reflectScalarBitState st).covered = Finset.univ := by
  constructor
  · intro h
    change edgeSetOfMask st.cov = Finset.univ
    rw [h]
    exact edgeSetOfMask_fullEdges
  · intro hcover
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 23
    · let e : Fin 23 := ⟨i,hi⟩
      have hmem : e ∈ edgeSetOfMask st.cov := by
        have hu : e ∈ (reflectScalarBitState st).covered := by
          rw [hcover]
          exact Finset.mem_univ e
        simpa [reflectScalarBitState] using hu
      have hcovbit : st.cov.testBit i = true := (mem_edgeSetOfMask _ _).mp hmem
      rw [hcovbit, fullEdges_testBit_of_lt i hi]
    · have hi23 : 23 ≤ i := Nat.le_of_not_lt hi
      have hfull23 : fullEdges < 2^23 := by decide
      have hpow : 2^23 ≤ 2^i := Nat.pow_le_pow_right (by decide) hi23
      have hcovlt : st.cov < 2^i := lt_of_lt_of_le (lt_of_le_of_lt hbound hfull23) hpow
      have hfulllt : fullEdges < 2^i := lt_of_lt_of_le hfull23 hpow
      rw [Nat.testBit_eq_false_of_lt hcovlt, Nat.testBit_eq_false_of_lt hfulllt]

/-- If a bounded coverage mask is not full, the executable missing-edge scan finds an edge. -/
theorem ctz23_missing_lt_of_cov_ne_full (st : ScalarBitState)
    (hbound : st.cov ≤ fullEdges) (hne : st.cov ≠ fullEdges) :
    ctz23 (fullEdges ^^^ st.cov) < 23 := by
  by_contra hnotlt
  have hle := ctz23_le_23 (fullEdges ^^^ st.cov)
  have hge : 23 ≤ ctz23 (fullEdges ^^^ st.cov) := Nat.le_of_not_lt hnotlt
  have h23 : ctz23 (fullEdges ^^^ st.cov) = 23 := le_antisymm hle hge
  have hnolow := ctz23_eq_twenty_three_no_low_bits _ h23
  have hcover : (reflectScalarBitState st).covered = Finset.univ := by
    ext e
    constructor
    · intro _
      exact Finset.mem_univ e
    · intro _
      have hmissfalse := hnolow e.val e.isLt
      have hxor := fullEdges_xor_testBit_of_lt st.cov e.val e.isLt
      rw [hmissfalse] at hxor
      have hcovbit : st.cov.testBit e.val = true := by
        cases hb : st.cov.testBit e.val
        · rw [hb] at hxor
          simp at hxor
        · rfl
      exact (mem_edgeSetOfMask _ _).mpr hcovbit
  exact hne ((cov_eq_fullEdges_iff_reflect_covered_univ st hbound).mpr hcover)

#print axioms edgeSetOfMask_fullEdges
#print axioms ctz23_missing_lt_of_cov_ne_full

/-- The semantic step agrees exactly with the executable bitmask state update. -/
theorem step_scalarOrder8Problem_reflect (target : Nat) (st : ScalarBitState) (c : Fin 79) :
    step (scalarOrder8Problem target) (reflectScalarBitState st) c =
      reflectScalarBitState
        { cov := st.cov ||| candEdges.getD c.val 0
          sh := st.sh + ScalarTreeScan.candScalarShape.getD c.val 0 } := by
  cases st
  simp [step, reflectScalarBitState, scalarOrder8Problem, edgeSetOfMask_lor]

#print axioms step_scalarOrder8Problem_reflect

/-- Executable options at a bitmask state, exactly as computed by the scan. -/
def scalarExecOptions (target : Nat) (st : ScalarBitState) : List Nat :=
  let pair := ctz23 (fullEdges ^^^ st.cov)
  (TreeScan.calcOptions st.cov pair).filter fun ci =>
    ScalarTreeScan.validScalarOption target st.sh ci

/-- Semantic branching options are exactly the executable filtered options, reflected across
`Fin 79` candidate indices.  This is the central finite-table reflection lemma. -/
theorem mem_scalarSemanticOptions_iff_mem_scalarExecOptions
    (target : Nat) (st : ScalarBitState) (c : Fin 79)
    (hlt : ctz23 (fullEdges ^^^ st.cov) < 23) :
    c ∈ options (scalarOrder8Problem target) (scalarOrder8Viable target)
        chooseScalarLeastUncovered (reflectScalarBitState st) ↔
      c.val ∈ scalarExecOptions target st := by
  let pair := ctz23 (fullEdges ^^^ st.cov)
  let e0 : Fin 23 := ⟨pair, by simpa [pair] using hlt⟩
  have hchoose : chooseScalarLeastUncovered (reflectScalarBitState st) = some e0 :=
    chooseScalarLeastUncovered_reflect_eq_ctz st hlt
  rw [mem_options_iff]
  constructor
  · intro hopt
    rcases hopt with ⟨⟨e,hechoose,heedge⟩,hdisj,hviable⟩
    have heeq : e = e0 := by
      rw [hchoose] at hechoose
      exact (Option.some.inj hechoose).symm
    subst e
    rw [scalarExecOptions, List.mem_filter]
    constructor
    · unfold TreeScan.calcOptions
      rw [List.mem_filter]
      constructor
      · have hebit : Nat.testBit (candEdges.getD c.val 0) e0.val = true :=
          (mem_edgeSetOfMask _ _).mp heedge
        exact (mem_edgeCandList_iff_edge_bit e0 c).mpr hebit
      · have hland : candEdges.getD c.val 0 &&& st.cov = 0 := by
          exact (disjoint_edgeSetOfMask_iff_land_eq_zero_of_le (candEdge_le_fullEdges c)).mp hdisj
        exact beq_iff_eq.mpr hland
    · exact hviable
  · intro hm
    rw [scalarExecOptions, List.mem_filter] at hm
    rcases hm with ⟨hraw,hviable⟩
    unfold TreeScan.calcOptions at hraw
    rw [List.mem_filter] at hraw
    rcases hraw with ⟨hlist,hlandbool⟩
    have heedge : e0 ∈ edgeSetOfMask (candEdges.getD c.val 0) := by
      have hbit := (mem_edgeCandList_iff_edge_bit e0 c).mp hlist
      exact (mem_edgeSetOfMask _ _).mpr hbit
    have hdisj : Disjoint (edgeSetOfMask (candEdges.getD c.val 0)) (reflectScalarBitState st).covered := by
      have hland : candEdges.getD c.val 0 &&& st.cov = 0 := beq_iff_eq.mp hlandbool
      exact (disjoint_edgeSetOfMask_iff_land_eq_zero_of_le (candEdge_le_fullEdges c)).mpr hland
    exact ⟨⟨e0,hchoose,heedge⟩,hdisj,hviable⟩

#print axioms mem_scalarSemanticOptions_iff_mem_scalarExecOptions

/-- Total conversion of a natural candidate index to `Fin 79`; correctness is separately
proved for indices already known to be below79. -/
def fin79OfNat (n : Nat) : Fin 79 :=
  ⟨n % 79, Nat.mod_lt n (by decide)⟩

theorem fin79OfNat_val_of_lt (n : Nat) (h : n < 79) :
    (fin79OfNat n).val = n := by
  exact Nat.mod_eq_of_lt h

/-- Row-indexed form of candidate-list entry bounds. -/
theorem edgeCandLists_rows_entries_lt79 :
    (List.range 23).all (fun e =>
      (edgeCandLists.getD e []).all fun ci => ci < 79) = true := by
  decide +kernel

theorem lt79_of_mem_edgeCandList (e : Fin 23) (ci : Nat)
    (hm : ci ∈ edgeCandLists.getD e.val []) : ci < 79 := by
  have hrow := (List.all_eq_true.mp edgeCandLists_rows_entries_lt79) e.val
    (List.mem_range.mpr e.isLt)
  exact of_decide_eq_true ((List.all_eq_true.mp hrow) ci hm)

theorem lt79_of_mem_scalarExecOptions (target : Nat) (st : ScalarBitState) (ci : Nat)
    (hlt : ctz23 (fullEdges ^^^ st.cov) < 23)
    (hm : ci ∈ scalarExecOptions target st) : ci < 79 := by
  let pair := ctz23 (fullEdges ^^^ st.cov)
  let e0 : Fin 23 := ⟨pair, by simpa [pair] using hlt⟩
  rw [scalarExecOptions, List.mem_filter] at hm
  unfold TreeScan.calcOptions at hm
  rw [List.mem_filter] at hm
  exact lt79_of_mem_edgeCandList e0 ci hm.1.1

/-- An executable option index reflects to a semantic option in `Fin 79`. -/
theorem mem_scalarSemanticOptions_of_mem_scalarExecOptions
    (target : Nat) (st : ScalarBitState) (ci : Nat)
    (hlt : ctz23 (fullEdges ^^^ st.cov) < 23)
    (hm : ci ∈ scalarExecOptions target st) :
    fin79OfNat ci ∈ options (scalarOrder8Problem target) (scalarOrder8Viable target)
      chooseScalarLeastUncovered (reflectScalarBitState st) := by
  have hci : ci < 79 := lt79_of_mem_scalarExecOptions target st ci hlt hm
  have hval : (fin79OfNat ci).val = ci := fin79OfNat_val_of_lt ci hci
  have hm' : (fin79OfNat ci).val ∈ scalarExecOptions target st := by
    rwa [hval]
  exact (mem_scalarSemanticOptions_iff_mem_scalarExecOptions target st (fin79OfNat ci) hlt).mpr hm'

/-- If the executable option list is empty, the semantic option finset is empty. -/
theorem scalarSemanticOptions_empty_of_scalarExecOptions_nil
    (target : Nat) (st : ScalarBitState)
    (hlt : ctz23 (fullEdges ^^^ st.cov) < 23)
    (hempty : scalarExecOptions target st = []) :
    options (scalarOrder8Problem target) (scalarOrder8Viable target)
      chooseScalarLeastUncovered (reflectScalarBitState st) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  have hm := (mem_scalarSemanticOptions_iff_mem_scalarExecOptions target st c hlt).mp hc
  rw [hempty] at hm
  simp at hm

#print axioms mem_scalarSemanticOptions_of_mem_scalarExecOptions
#print axioms scalarSemanticOptions_empty_of_scalarExecOptions_nil

/-- Remaining arithmetic obligation for the lowclique branch: any candidate participating in
a semantic completion must pass this monotone filter.  In the final integration this will be
proved from the exact shape target plus the lowclique incidence cost/support constraints. -/
def scalarOrder8ViableSoundObligation (target : Nat) : Prop :=
  ViableSound (scalarOrder8Problem target) (scalarOrder8Viable target)

/-- Convert an executable search tree to the semantic tree type, using bounded recursion just
as in the executable validator. -/
def scalarTreeOfONode : Nat → TreeScan.ONode → ScalarExactCoverReflection.Tree (Fin 79)
  | 0, _ => .mk []
  | fuel+1, node =>
      .mk (node.children.map fun ch => (fin79OfNat ch.1, scalarTreeOfONode fuel ch.2))

#print axioms scalarTreeOfONode


/-- Full-cover unfolding of the executable validator, with no boolean simplification. -/
theorem validNode_succ_full (fuel target cov sh status pair : Nat)
    (children : List (Nat × TreeScan.ONode))
    (hcov : (cov == fullEdges) = true) :
    ScalarTreeScan.validScalarNode (fuel+1) target (TreeScan.ONode.mk status pair children) cov sh =
      (sh != target && status == 0 && pair == 255 && children.isEmpty) := by
  rw [ScalarTreeScan.validScalarNode.eq_2]
  rw [hcov]
  rfl

/-- Non-full unfolding of the executable validator, with no boolean simplification. -/
theorem validNode_succ_nonfull (fuel target cov sh status pair : Nat)
    (children : List (Nat × TreeScan.ONode))
    (hcov : (cov == fullEdges) = false) :
    ScalarTreeScan.validScalarNode (fuel+1) target (TreeScan.ONode.mk status pair children) cov sh =
      (pair == ctz23 (fullEdges ^^^ cov) &&
        if ((TreeScan.calcOptions cov (ctz23 (fullEdges ^^^ cov))).filter fun ci =>
              ScalarTreeScan.validScalarOption target sh ci).isEmpty then
          (status == 0 && children.isEmpty)
        else
          (status == 2 && TreeScan.childKeys children ==
              ((TreeScan.calcOptions cov (ctz23 (fullEdges ^^^ cov))).filter fun ci =>
                ScalarTreeScan.validScalarOption target sh ci) &&
            children.all fun ch =>
              ScalarTreeScan.validScalarNode fuel target ch.2
                (cov ||| candEdges.getD ch.1 0)
                (sh + ScalarTreeScan.candScalarShape.getD ch.1 0))) := by
  rw [ScalarTreeScan.validScalarNode.eq_2]
  rw [hcov]
  rfl

/-- Main recursive reflection theorem: executable node validation implies semantic tree validation
at the reflected bitmask state. -/
theorem validScalarNode_reflects_validTree :
    ∀ fuel target (st : ScalarBitState) (node : TreeScan.ONode),
      st.cov ≤ fullEdges →
      ScalarTreeScan.validScalarNode fuel target node st.cov st.sh = true →
      validTree (scalarOrder8Problem target) (scalarOrder8Viable target) chooseScalarLeastUncovered
        fuel (reflectScalarBitState st) (scalarTreeOfONode fuel node) = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro target st node hbound hv
      rw [ScalarTreeScan.validScalarNode.eq_1] at hv
      simp at hv
  | succ fuel ih =>
      intro target st node hbound hv
      cases node with
      | mk status pair chs =>
          have htreenode :
              scalarTreeOfONode (fuel+1) (TreeScan.ONode.mk status pair chs) =
                Tree.mk (List.map (fun ch => (fin79OfNat ch.1, scalarTreeOfONode fuel ch.2)) chs) := rfl
          by_cases hcovfull : st.cov = fullEdges
          · have hcovbeq : (st.cov == fullEdges) = true := beq_iff_eq.mpr hcovfull
            rw [validNode_succ_full fuel target st.cov st.sh status pair chs hcovbeq] at hv
            simp at hv
            have hshneq : st.sh ≠ target := hv.1.1.1
            have hchildempty : chs = [] := hv.2
            rw [htreenode]
            rw [ScalarExactCoverReflection.validTree.eq_2]
            have hcoveruniv : (reflectScalarBitState st).covered = Finset.univ :=
              (cov_eq_fullEdges_iff_reflect_covered_univ st hbound).mp hcovfull
            rw [if_pos hcoveruniv]
            apply Bool.and_eq_true_iff.mpr
            constructor
            · rw [hchildempty]
              rfl
            · apply decide_eq_true
              change st.sh ≠ target
              exact hshneq
          · have hcovbeq : (st.cov == fullEdges) = false := by
              cases hb : st.cov == fullEdges
              · rfl
              · exact False.elim (hcovfull (beq_iff_eq.mp hb))
            rw [validNode_succ_nonfull fuel target st.cov st.sh status pair chs hcovbeq] at hv
            have hbranch := (Bool.and_eq_true_iff.mp hv).2
            have hctz : ctz23 (fullEdges ^^^ st.cov) < 23 :=
              ctz23_missing_lt_of_cov_ne_full st hbound hcovfull
            rw [htreenode]
            rw [ScalarExactCoverReflection.validTree.eq_2]
            have hnotcover : ¬ (reflectScalarBitState st).covered = Finset.univ := by
              intro hc
              exact hcovfull ((cov_eq_fullEdges_iff_reflect_covered_univ st hbound).mpr hc)
            rw [if_neg hnotcover]
            have hoptseq :
                ((TreeScan.calcOptions st.cov (ctz23 (fullEdges ^^^ st.cov))).filter fun ci =>
                  ScalarTreeScan.validScalarOption target st.sh ci) = scalarExecOptions target st := rfl
            rw [hoptseq] at hbranch
            cases hexec : scalarExecOptions target st with
            | nil =>
                rw [hexec] at hbranch
                simp at hbranch
                have hsempty := scalarSemanticOptions_empty_of_scalarExecOptions_nil target st hctz hexec
                have hcard0 : (options (scalarOrder8Problem target) (scalarOrder8Viable target)
                    chooseScalarLeastUncovered (reflectScalarBitState st)).card = 0 := by
                  rw [hsempty]
                  simp
                rw [if_pos hcard0]
                cases chs with
                | nil => rfl
                | cons ch rest =>
                    have hce : ch :: rest = [] := hbranch.2
                    simp at hce
            | cons opt rest =>
                rw [hexec] at hbranch
                simp at hbranch
                rcases hbranch with ⟨⟨hstatus,hkeysbool⟩,hrec⟩
                have hoptmem : opt ∈ scalarExecOptions target st := by
                  rw [hexec]
                  simp
                have hoptsem := mem_scalarSemanticOptions_of_mem_scalarExecOptions target st opt hctz hoptmem
                have hcardpos : 0 < (options (scalarOrder8Problem target) (scalarOrder8Viable target)
                    chooseScalarLeastUncovered (reflectScalarBitState st)).card :=
                  Finset.card_pos.mpr ⟨fin79OfNat opt,hoptsem⟩
                have hcardne : ¬ (options (scalarOrder8Problem target) (scalarOrder8Viable target)
                    chooseScalarLeastUncovered (reflectScalarBitState st)).card = 0 := by omega
                rw [if_neg hcardne]
                apply Bool.and_eq_true_iff.mpr
                constructor
                · apply List.all_eq_true.mpr
                  intro rch hrch
                  rcases List.mem_map.mp hrch with ⟨och,hoch,rfl⟩
                  have hvrec := hrec och.1 och.2 hoch
                  have hkmem : och.1 ∈ TreeScan.childKeys chs := by
                    unfold TreeScan.childKeys
                    exact List.mem_map.mpr ⟨och,hoch,rfl⟩
                  rw [hkeysbool] at hkmem
                  have hkmemexec : och.1 ∈ scalarExecOptions target st := by
                    rw [hexec]
                    exact hkmem
                  have hklt : och.1 < 79 :=
                    lt79_of_mem_scalarExecOptions target st och.1 hctz hkmemexec
                  have hfinval : (fin79OfNat och.1).val = och.1 :=
                    fin79OfNat_val_of_lt och.1 hklt
                  have hchildbound :
                      (st.cov ||| candEdges.getD och.1 0) ≤ fullEdges :=
                    lor_le_fullEdges_of_le hbound (candEdge_le_fullEdges ⟨och.1,hklt⟩)
                  have hstep := step_scalarOrder8Problem_reflect target st (fin79OfNat och.1)
                  rw [hfinval] at hstep
                  rw [hstep]
                  exact ih target
                    { cov := st.cov ||| candEdges.getD och.1 0
                      sh := st.sh + ScalarTreeScan.candScalarShape.getD och.1 0 }
                    och.2 hchildbound hvrec
                · apply List.all_eq_true.mpr
                  intro c hc
                  have hcopt : c ∈ options (scalarOrder8Problem target) (scalarOrder8Viable target)
                      chooseScalarLeastUncovered (reflectScalarBitState st) :=
                    Finset.mem_toList.mp hc
                  have hcexec : c.val ∈ scalarExecOptions target st :=
                    (mem_scalarSemanticOptions_iff_mem_scalarExecOptions target st c hctz).mp hcopt
                  rw [hexec] at hcexec
                  rw [← hkeysbool] at hcexec
                  unfold TreeScan.childKeys at hcexec
                  rcases List.mem_map.mp hcexec with ⟨och,hoch,hfst⟩
                  have hfinval : (fin79OfNat och.1).val = c.val := by
                    rw [hfst]
                    exact fin79OfNat_val_of_lt c.val c.isLt
                  have hkeyeq : fin79OfNat och.1 = c := Fin.ext hfinval
                  apply List.any_eq_true.mpr
                  refine ⟨(fin79OfNat och.1, scalarTreeOfONode fuel och.2),?_,?_⟩
                  · exact List.mem_map.mpr ⟨och,hoch,rfl⟩
                  · simp [hkeyeq]

#print axioms validScalarNode_reflects_validTree

/-- Executable validation with the explicit coverage-bound invariant needed by reflection.
All states reachable from the initial exact-cover scan satisfy this invariant. -/
def scalarOrder8ExecValid (target fuel : Nat) (st : ScalarBitState) (tree : TreeScan.ONode) : Bool :=
  decide (st.cov ≤ fullEdges) &&
    ScalarTreeScan.validScalarNode fuel target tree st.cov st.sh

/-- The executable/semantic reflection instance for order-8 exact-cover trees. -/
def scalarOrder8ExecutableReflection (target : Nat) :
    ExecutableReflection (scalarOrder8Problem target) (scalarOrder8Viable target)
      chooseScalarLeastUncovered ScalarBitState TreeScan.ONode where
  reflectState := reflectScalarBitState
  reflectTree := scalarTreeOfONode
  execValid := scalarOrder8ExecValid target
  reflects := by
    intro fuel st tree hv
    unfold scalarOrder8ExecValid at hv
    have hand := Bool.and_eq_true_iff.mp hv
    have hbound : st.cov ≤ fullEdges := of_decide_eq_true hand.1
    exact validScalarNode_reflects_validTree fuel target st tree hbound hand.2


theorem edgeSetOfMask_zero : edgeSetOfMask 0 = ∅ := by
  ext e
  simp [edgeSetOfMask]

/-- Root bitmask state of every exceptional scan. -/
def initialScalarBitState : ScalarBitState := ⟨0,0⟩

theorem reflect_initialScalarBitState :
    reflectScalarBitState initialScalarBitState = ⟨∅,0⟩ := by
  unfold reflectScalarBitState initialScalarBitState
  rw [edgeSetOfMask_zero]

#print axioms scalarOrder8ExecutableReflection
#print axioms reflect_initialScalarBitState



#print axioms validScalarNode_reflects_validTree
#print axioms scalarOrder8ExecutableReflection
#print axioms reflect_initialScalarBitState


/-- Kernel validation of scalar exceptional tree 0 at the reflected root state. -/
theorem scalarTree0_exec_valid :
    scalarOrder8ExecValid ScalarTreeScan.scalarTarget0 32 initialScalarBitState
      ScalarTreeScan.scalarTree0 = true := by
  unfold scalarOrder8ExecValid initialScalarBitState
  apply Bool.and_eq_true_iff.mpr
  exact ⟨by decide, ScalarTreeScan.scalarTree0_scan_valid⟩

/-- Certified reflection of scalar exceptional tree 0. -/
def certifiedScalarTree0 :
    CertifiedTree (scalarOrder8Problem ScalarTreeScan.scalarTarget0)
      (scalarOrder8Viable ScalarTreeScan.scalarTarget0)
      chooseScalarLeastUncovered ScalarBitState TreeScan.ONode where
  fuel := 32
  tree := ScalarTreeScan.scalarTree0
  exec := scalarOrder8ExecutableReflection ScalarTreeScan.scalarTarget0
  viable_sound := scalarOrder8ViableSound ScalarTreeScan.scalarTarget0
  choose_sound := chooseScalarLeastUncovered_sound
  initial := initialScalarBitState
  initial_reflect := reflect_initialScalarBitState
  exec_valid := scalarTree0_exec_valid

theorem no_completion_scalarTree0 :
    ¬ ∃ T, Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget0) ⟨∅,0⟩ T :=
  no_completion_of_certifiedTree _ _ _ certifiedScalarTree0

#print axioms scalarTree0_exec_valid
#print axioms no_completion_scalarTree0


/-- Kernel validation of scalar exceptional tree 1 at the reflected root state. -/
theorem scalarTree1_exec_valid :
    scalarOrder8ExecValid ScalarTreeScan.scalarTarget1 32 initialScalarBitState
      ScalarTreeScan.scalarTree1 = true := by
  unfold scalarOrder8ExecValid initialScalarBitState
  apply Bool.and_eq_true_iff.mpr
  exact ⟨by decide, ScalarTreeScan.scalarTree1_scan_valid⟩

/-- Certified reflection of scalar exceptional tree 1. -/
def certifiedScalarTree1 :
    CertifiedTree (scalarOrder8Problem ScalarTreeScan.scalarTarget1)
      (scalarOrder8Viable ScalarTreeScan.scalarTarget1)
      chooseScalarLeastUncovered ScalarBitState TreeScan.ONode where
  fuel := 32
  tree := ScalarTreeScan.scalarTree1
  exec := scalarOrder8ExecutableReflection ScalarTreeScan.scalarTarget1
  viable_sound := scalarOrder8ViableSound ScalarTreeScan.scalarTarget1
  choose_sound := chooseScalarLeastUncovered_sound
  initial := initialScalarBitState
  initial_reflect := reflect_initialScalarBitState
  exec_valid := scalarTree1_exec_valid

theorem no_completion_scalarTree1 :
    ¬ ∃ T, Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget1) ⟨∅,0⟩ T :=
  no_completion_of_certifiedTree _ _ _ certifiedScalarTree1

#print axioms scalarTree1_exec_valid
#print axioms no_completion_scalarTree1


/-- Kernel validation of scalar exceptional tree 2 at the reflected root state. -/
theorem scalarTree2_exec_valid :
    scalarOrder8ExecValid ScalarTreeScan.scalarTarget2 32 initialScalarBitState
      ScalarTreeScan.scalarTree2 = true := by
  unfold scalarOrder8ExecValid initialScalarBitState
  apply Bool.and_eq_true_iff.mpr
  exact ⟨by decide, ScalarTreeScan.scalarTree2_scan_valid⟩

/-- Certified reflection of scalar exceptional tree 2. -/
def certifiedScalarTree2 :
    CertifiedTree (scalarOrder8Problem ScalarTreeScan.scalarTarget2)
      (scalarOrder8Viable ScalarTreeScan.scalarTarget2)
      chooseScalarLeastUncovered ScalarBitState TreeScan.ONode where
  fuel := 32
  tree := ScalarTreeScan.scalarTree2
  exec := scalarOrder8ExecutableReflection ScalarTreeScan.scalarTarget2
  viable_sound := scalarOrder8ViableSound ScalarTreeScan.scalarTarget2
  choose_sound := chooseScalarLeastUncovered_sound
  initial := initialScalarBitState
  initial_reflect := reflect_initialScalarBitState
  exec_valid := scalarTree2_exec_valid

theorem no_completion_scalarTree2 :
    ¬ ∃ T, Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget2) ⟨∅,0⟩ T :=
  no_completion_of_certifiedTree _ _ _ certifiedScalarTree2

#print axioms scalarTree2_exec_valid
#print axioms no_completion_scalarTree2


/-- Kernel validation of scalar exceptional tree 3 at the reflected root state. -/
theorem scalarTree3_exec_valid :
    scalarOrder8ExecValid ScalarTreeScan.scalarTarget3 32 initialScalarBitState
      ScalarTreeScan.scalarTree3 = true := by
  unfold scalarOrder8ExecValid initialScalarBitState
  apply Bool.and_eq_true_iff.mpr
  exact ⟨by decide, ScalarTreeScan.scalarTree3_scan_valid⟩

/-- Certified reflection of scalar exceptional tree 3. -/
def certifiedScalarTree3 :
    CertifiedTree (scalarOrder8Problem ScalarTreeScan.scalarTarget3)
      (scalarOrder8Viable ScalarTreeScan.scalarTarget3)
      chooseScalarLeastUncovered ScalarBitState TreeScan.ONode where
  fuel := 32
  tree := ScalarTreeScan.scalarTree3
  exec := scalarOrder8ExecutableReflection ScalarTreeScan.scalarTarget3
  viable_sound := scalarOrder8ViableSound ScalarTreeScan.scalarTarget3
  choose_sound := chooseScalarLeastUncovered_sound
  initial := initialScalarBitState
  initial_reflect := reflect_initialScalarBitState
  exec_valid := scalarTree3_exec_valid

theorem no_completion_scalarTree3 :
    ¬ ∃ T, Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget3) ⟨∅,0⟩ T :=
  no_completion_of_certifiedTree _ _ _ certifiedScalarTree3

#print axioms scalarTree3_exec_valid
#print axioms no_completion_scalarTree3


/-- Kernel validation of scalar exceptional tree 4 at the reflected root state. -/
theorem scalarTree4_exec_valid :
    scalarOrder8ExecValid ScalarTreeScan.scalarTarget4 32 initialScalarBitState
      ScalarTreeScan.scalarTree4 = true := by
  unfold scalarOrder8ExecValid initialScalarBitState
  apply Bool.and_eq_true_iff.mpr
  exact ⟨by decide, ScalarTreeScan.scalarTree4_scan_valid⟩

/-- Certified reflection of scalar exceptional tree 4. -/
def certifiedScalarTree4 :
    CertifiedTree (scalarOrder8Problem ScalarTreeScan.scalarTarget4)
      (scalarOrder8Viable ScalarTreeScan.scalarTarget4)
      chooseScalarLeastUncovered ScalarBitState TreeScan.ONode where
  fuel := 32
  tree := ScalarTreeScan.scalarTree4
  exec := scalarOrder8ExecutableReflection ScalarTreeScan.scalarTarget4
  viable_sound := scalarOrder8ViableSound ScalarTreeScan.scalarTarget4
  choose_sound := chooseScalarLeastUncovered_sound
  initial := initialScalarBitState
  initial_reflect := reflect_initialScalarBitState
  exec_valid := scalarTree4_exec_valid

theorem no_completion_scalarTree4 :
    ¬ ∃ T, Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget4) ⟨∅,0⟩ T :=
  no_completion_of_certifiedTree _ _ _ certifiedScalarTree4

#print axioms scalarTree4_exec_valid
#print axioms no_completion_scalarTree4


/-- Kernel validation of scalar exceptional tree 5 at the reflected root state. -/
theorem scalarTree5_exec_valid :
    scalarOrder8ExecValid ScalarTreeScan.scalarTarget5 32 initialScalarBitState
      ScalarTreeScan.scalarTree5 = true := by
  unfold scalarOrder8ExecValid initialScalarBitState
  apply Bool.and_eq_true_iff.mpr
  exact ⟨by decide, ScalarTreeScan.scalarTree5_scan_valid⟩

/-- Certified reflection of scalar exceptional tree 5. -/
def certifiedScalarTree5 :
    CertifiedTree (scalarOrder8Problem ScalarTreeScan.scalarTarget5)
      (scalarOrder8Viable ScalarTreeScan.scalarTarget5)
      chooseScalarLeastUncovered ScalarBitState TreeScan.ONode where
  fuel := 32
  tree := ScalarTreeScan.scalarTree5
  exec := scalarOrder8ExecutableReflection ScalarTreeScan.scalarTarget5
  viable_sound := scalarOrder8ViableSound ScalarTreeScan.scalarTarget5
  choose_sound := chooseScalarLeastUncovered_sound
  initial := initialScalarBitState
  initial_reflect := reflect_initialScalarBitState
  exec_valid := scalarTree5_exec_valid

theorem no_completion_scalarTree5 :
    ¬ ∃ T, Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget5) ⟨∅,0⟩ T :=
  no_completion_of_certifiedTree _ _ _ certifiedScalarTree5

#print axioms scalarTree5_exec_valid
#print axioms no_completion_scalarTree5

end Order8ScalarRecursiveReflection
