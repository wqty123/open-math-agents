import Order8RawMinChooser

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-!
# Recursive reflection of the raw-minimum cost-21 exact-cover tree

This file connects the 2837-node executable scan certificate to the generic semantic exact-cover
tree interface.  The reflected problem is unshaped; exact-cover obstruction means that no exact
cover can satisfy the stricter cost cap 21 needed in the `m≥9` case.
-/

namespace Order8RawMinSemantic

open Order8BitDFS ExactCoverTreeReflection Order8SemanticReflection Order8RawMinScan

/-- Executable options of the raw-minimum scan at a bitmask state. -/
def coreExecOptions (st : BitState) : List Nat :=
  let pair := chooseRawMin st.cov
  (TreeScan.calcOptions st.cov pair).filter fun ci =>
    validCoreOption st.inc ci

/-- Semantic viability agrees definitionally with executable core validation. -/
theorem core21Viable_reflect_eq_validCoreOption (st : BitState) (c : Fin 79) :
    core21Viable (reflectBitState st) c = validCoreOption st.inc c.val := rfl

/-- Semantic branching options are exactly executable filtered raw-minimum options. -/
theorem mem_coreSemanticOptions_iff_mem_coreExecOptions
    (st : BitState) (c : Fin 79)
    (hbound : st.cov ≤ fullEdges) (hnotfull : st.cov ≠ fullEdges) :
    c ∈ options core21Problem core21Viable chooseRawMinOracle (reflectBitState st) ↔
      c.val ∈ coreExecOptions st := by
  classical
  obtain ⟨e0,hchoose,hval⟩ := exists_chooseRawMinOracle_reflect st hbound hnotfull
  have hpairlt : chooseRawMin st.cov < 23 := by
    rw [← hval]
    exact e0.isLt
  let pair := chooseRawMin st.cov
  let epair : Fin 23 := ⟨pair,hpairlt⟩
  have he0pair : e0 = epair := by
    apply Fin.ext
    exact hval
  rw [mem_options_iff]
  constructor
  · intro hopt
    rcases hopt with ⟨⟨e,hechoose,heedge⟩,hdisj,hviable⟩
    have heeq : e = e0 := by
      rw [hchoose] at hechoose
      exact (Option.some.inj hechoose).symm
    subst e
    rw [coreExecOptions, List.mem_filter]
    constructor
    · unfold TreeScan.calcOptions
      rw [List.mem_filter]
      constructor
      · have heedge' : epair ∈ edgeSetOfMask (candEdges.getD c.val 0) := by
          rw [← he0pair]
          exact heedge
        have hebit : Nat.testBit (candEdges.getD c.val 0) pair = true :=
          (mem_edgeSetOfMask _ _).mp heedge'
        exact (mem_edgeCandList_iff_edge_bit epair c).mpr hebit
      · have hland : candEdges.getD c.val 0 &&& st.cov = 0 :=
          (disjoint_edgeSetOfMask_iff_land_eq_zero_of_le (candEdge_le_fullEdges c)).mp hdisj
        exact beq_iff_eq.mpr hland
    · rw [core21Viable_reflect_eq_validCoreOption] at hviable
      exact hviable
  · intro hm
    rw [coreExecOptions, List.mem_filter] at hm
    rcases hm with ⟨hraw,hviable⟩
    unfold TreeScan.calcOptions at hraw
    rw [List.mem_filter] at hraw
    rcases hraw with ⟨hlist,hlandbool⟩
    have heedge : e0 ∈ edgeSetOfMask (candEdges.getD c.val 0) := by
      have hbit := (mem_edgeCandList_iff_edge_bit epair c).mp hlist
      have heedgepair : epair ∈ edgeSetOfMask (candEdges.getD c.val 0) :=
        (mem_edgeSetOfMask _ _).mpr hbit
      rw [he0pair]
      exact heedgepair
    have hdisj : Disjoint (edgeSetOfMask (candEdges.getD c.val 0)) (reflectBitState st).covered := by
      have hland : candEdges.getD c.val 0 &&& st.cov = 0 := beq_iff_eq.mp hlandbool
      exact (disjoint_edgeSetOfMask_iff_land_eq_zero_of_le (candEdge_le_fullEdges c)).mpr hland
    have hvsem : core21Viable (reflectBitState st) c = true := by
      rw [core21Viable_reflect_eq_validCoreOption]
      exact hviable
    exact ⟨⟨e0,hchoose,heedge⟩,hdisj,hvsem⟩

#print axioms mem_coreSemanticOptions_iff_mem_coreExecOptions

/-- An executable option index reflects to a semantic option in `Fin 79`. -/
theorem mem_coreSemanticOptions_of_mem_coreExecOptions
    (st : BitState) (ci : Nat)
    (hbound : st.cov ≤ fullEdges) (hnotfull : st.cov ≠ fullEdges)
    (hm : ci ∈ coreExecOptions st) :
    fin79OfNat ci ∈ options core21Problem core21Viable chooseRawMinOracle (reflectBitState st) := by
  have hci : ci < 79 := by
    rw [coreExecOptions, List.mem_filter] at hm
    unfold TreeScan.calcOptions at hm
    rw [List.mem_filter] at hm
    let pair := chooseRawMin st.cov
    have hpairlt : pair < 23 := chooseRawMin_lt_of_cov_ne_full st.cov hbound hnotfull
    let epair : Fin 23 := ⟨pair,hpairlt⟩
    exact lt79_of_mem_edgeCandList epair ci hm.1.1
  have hval : (fin79OfNat ci).val = ci := fin79OfNat_val_of_lt ci hci
  have hm' : (fin79OfNat ci).val ∈ coreExecOptions st := by
    rwa [hval]
  exact (mem_coreSemanticOptions_iff_mem_coreExecOptions st (fin79OfNat ci) hbound hnotfull).mpr hm'

/-- If executable raw-minimum options are empty, semantic options are empty. -/
theorem coreSemanticOptions_empty_of_coreExecOptions_nil
    (st : BitState)
    (hbound : st.cov ≤ fullEdges) (hnotfull : st.cov ≠ fullEdges)
    (hempty : coreExecOptions st = []) :
    options core21Problem core21Viable chooseRawMinOracle (reflectBitState st) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  have hm := (mem_coreSemanticOptions_iff_mem_coreExecOptions st c hbound hnotfull).mp hc
  rw [hempty] at hm
  simp at hm

/-- Bitmask step of the raw core scan; shape is unchanged because the unshaped problem has
zero row-shape increments. -/
def rawCoreBitStep (st : BitState) (ci : Nat) : BitState :=
  { cov := st.cov ||| candEdges.getD ci 0
    inc := st.inc + candIncAdd.getD ci 0
    sh := st.sh }

theorem step_core21Problem_reflect (st : BitState) (c : Fin 79) :
    step core21Problem (reflectBitState st) c =
      reflectBitState (rawCoreBitStep st c.val) := by
  cases st
  simp [step, reflectBitState, core21Problem, rawCoreBitStep, edgeSetOfMask_lor]

/-- Non-full unfolding of the executable raw-core validator. -/
theorem validCoreNode_succ_nonfull (fuel cov inc status pair : Nat)
    (children : List (Nat × TreeScan.ONode))
    (hcov : (cov == fullEdges) = false) :
    validCoreNode (fuel+1) (TreeScan.ONode.mk status pair children) cov inc =
      (pair == chooseRawMin cov &&
        if ((TreeScan.calcOptions cov (chooseRawMin cov)).filter fun ci =>
              validCoreOption inc ci).isEmpty then
          (status == 0 && children.isEmpty)
        else
          (status == 2 && TreeScan.childKeys children ==
              ((TreeScan.calcOptions cov (chooseRawMin cov)).filter fun ci =>
                validCoreOption inc ci) &&
            children.all fun ch =>
              validCoreNode fuel ch.2
                (cov ||| candEdges.getD ch.1 0)
                (inc + candIncAdd.getD ch.1 0))) := by
  rw [validCoreNode.eq_2]
  rw [hcov]
  rfl

/-- Main recursive reflection theorem for the raw-minimum cost-21 tree. -/
theorem validCoreNode_reflects_validTree :
    ∀ fuel (st : BitState) (node : TreeScan.ONode),
      st.cov ≤ fullEdges →
      validCoreNode fuel node st.cov st.inc = true →
      validTree core21Problem core21Viable chooseRawMinOracle
        fuel (reflectBitState st) (treeOfONode fuel node) = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro st node hbound hv
      rw [validCoreNode.eq_1] at hv
      simp at hv
  | succ fuel ih =>
      intro st node hbound hv
      cases node with
      | mk status pair chs =>
          have htreenode :
              treeOfONode (fuel+1) (TreeScan.ONode.mk status pair chs) =
                Tree.mk (List.map (fun ch => (fin79OfNat ch.1, treeOfONode fuel ch.2)) chs) := rfl
          by_cases hcovfull : st.cov = fullEdges
          · rw [validCoreNode.eq_2] at hv
            have hcovbeq : (st.cov == fullEdges) = true := beq_iff_eq.mpr hcovfull
            rw [hcovbeq] at hv
            simp at hv
          · have hcovbeq : (st.cov == fullEdges) = false := by
              cases hb : st.cov == fullEdges
              · rfl
              · exact False.elim (hcovfull (beq_iff_eq.mp hb))
            rw [validCoreNode_succ_nonfull fuel st.cov st.inc status pair chs hcovbeq] at hv
            have hbranch := (Bool.and_eq_true_iff.mp hv).2
            rw [htreenode]
            rw [ExactCoverTreeReflection.validTree.eq_2]
            have hnotcover : ¬ (reflectBitState st).covered = Finset.univ := by
              intro hc
              exact hcovfull ((cov_eq_fullEdges_iff_reflect_covered_univ st hbound).mpr hc)
            rw [if_neg hnotcover]
            have hoptseq :
                ((TreeScan.calcOptions st.cov (chooseRawMin st.cov)).filter fun ci =>
                  validCoreOption st.inc ci) = coreExecOptions st := rfl
            rw [hoptseq] at hbranch
            cases hexec : coreExecOptions st with
            | nil =>
                rw [hexec] at hbranch
                simp at hbranch
                have hsempty := coreSemanticOptions_empty_of_coreExecOptions_nil st hbound hcovfull hexec
                have hcard0 : (options core21Problem core21Viable
                    chooseRawMinOracle (reflectBitState st)).card = 0 := by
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
                have hoptmem : opt ∈ coreExecOptions st := by
                  rw [hexec]
                  simp
                have hoptsem := mem_coreSemanticOptions_of_mem_coreExecOptions st opt hbound hcovfull hoptmem
                have hcardpos : 0 < (options core21Problem core21Viable
                    chooseRawMinOracle (reflectBitState st)).card :=
                  Finset.card_pos.mpr ⟨fin79OfNat opt,hoptsem⟩
                have hcardne : ¬ (options core21Problem core21Viable
                    chooseRawMinOracle (reflectBitState st)).card = 0 := by omega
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
                  have hkmemexec : och.1 ∈ coreExecOptions st := by
                    rw [hexec]
                    exact hkmem
                  have hklt : och.1 < 79 := by
                    rw [coreExecOptions, List.mem_filter] at hkmemexec
                    unfold TreeScan.calcOptions at hkmemexec
                    rw [List.mem_filter] at hkmemexec
                    let pair0 := chooseRawMin st.cov
                    have hpairlt : pair0 < 23 := chooseRawMin_lt_of_cov_ne_full st.cov hbound hcovfull
                    let epair : Fin 23 := ⟨pair0,hpairlt⟩
                    exact lt79_of_mem_edgeCandList epair och.1 hkmemexec.1.1
                  have hfinval : (fin79OfNat och.1).val = och.1 :=
                    fin79OfNat_val_of_lt och.1 hklt
                  have hchildbound :
                      (st.cov ||| candEdges.getD och.1 0) ≤ fullEdges :=
                    lor_le_fullEdges_of_le hbound (candEdge_le_fullEdges ⟨och.1,hklt⟩)
                  have hstep := step_core21Problem_reflect st (fin79OfNat och.1)
                  rw [hfinval] at hstep
                  rw [hstep]
                  exact ih
                    (rawCoreBitStep st och.1)
                    och.2 hchildbound hvrec
                · apply List.all_eq_true.mpr
                  intro c hc
                  have hcopt : c ∈ options core21Problem core21Viable
                      chooseRawMinOracle (reflectBitState st) :=
                    Finset.mem_toList.mp hc
                  have hcexec : c.val ∈ coreExecOptions st :=
                    (mem_coreSemanticOptions_iff_mem_coreExecOptions st c hbound hcovfull).mp hcopt
                  rw [hexec] at hcexec
                  rw [← hkeysbool] at hcexec
                  unfold TreeScan.childKeys at hcexec
                  rcases List.mem_map.mp hcexec with ⟨och,hoch,hfst⟩
                  have hfinval : (fin79OfNat och.1).val = c.val := by
                    rw [hfst]
                    exact fin79OfNat_val_of_lt c.val c.isLt
                  have hkeyeq : fin79OfNat och.1 = c := Fin.ext hfinval
                  apply List.any_eq_true.mpr
                  refine ⟨(fin79OfNat och.1, treeOfONode fuel och.2),?_,?_⟩
                  · exact List.mem_map.mpr ⟨och,hoch,rfl⟩
                  · simp [hkeyeq]

#print axioms validCoreNode_reflects_validTree

/-- Executable validation with the explicit coverage-bound invariant needed by reflection. -/
def coreExecValid (fuel : Nat) (st : BitState) (tree : TreeScan.ONode) : Bool :=
  decide (st.cov ≤ fullEdges) &&
    validCoreNode fuel tree st.cov st.inc

/-- Executable/semantic reflection instance for the raw-minimum cost-21 scan. -/
def core21ExecutableReflection :
    ExecutableReflection core21Problem core21Viable chooseRawMinOracle BitState TreeScan.ONode where
  reflectState := reflectBitState
  reflectTree := treeOfONode
  execValid := coreExecValid
  reflects := by
    intro fuel st tree hv
    unfold coreExecValid at hv
    have hand := Bool.and_eq_true_iff.mp hv
    have hbound : st.cov ≤ fullEdges := of_decide_eq_true hand.1
    exact validCoreNode_reflects_validTree fuel st tree hbound hand.2

/-- Root kernel validation of the raw-minimum cost-21 tree. -/
theorem rawmin_core_exec_valid :
    coreExecValid 32 initialBitState rawMinTree = true := by
  decide +kernel

/-- Certified semantic reflection of the raw-minimum cost-21 tree. -/
def certifiedRawMinTree :
    CertifiedTree core21Problem core21Viable chooseRawMinOracle BitState TreeScan.ONode where
  fuel := 32
  tree := rawMinTree
  exec := core21ExecutableReflection
  viable_sound := core21ViableSound
  choose_sound := chooseRawMinOracle_sound
  initial := initialBitState
  initial_reflect := reflect_initialBitState
  exec_valid := rawmin_core_exec_valid

/-- Semantic obstruction: no exact cover of the order-8 graph satisfies the cost-21 core profile. -/
theorem no_completion_rawmin_cost21 :
    ¬ ∃ T, Completion core21Problem ⟨∅,0,0⟩ T :=
  no_completion_of_certifiedTree _ _ _ certifiedRawMinTree

#print axioms no_completion_rawmin_cost21

end Order8RawMinSemantic
