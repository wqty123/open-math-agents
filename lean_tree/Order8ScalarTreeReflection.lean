import Order8ScalarExecutableReflection

namespace Order8SemanticReflection
open Order8BitDFS
open ExactCoverTreeReflection

def fin79OfNat (ci : Nat) : Fin 79 :=
  if h : ci < 79 then ⟨ci,h⟩ else ⟨0,by decide⟩

theorem fin79OfNat_val {ci : Nat} (h : ci < 79) :
    (fin79OfNat ci).val = ci := by
  unfold fin79OfNat
  rw [dif_pos h]

theorem fin79OfNat_eq {ci : Nat} (c : Fin 79) (h : c.val = ci) :
    fin79OfNat ci = c := by
  apply Fin.ext
  rw [fin79OfNat_val (by omega)]
  exact h.symm

def convertONode : Nat → TreeScan.ONode → Tree (Fin 79)
  | 0, _ => .mk []
  | fuel+1, .mk _ _ children =>
      .mk (children.map fun ch => (fin79OfNat ch.1, convertONode fuel ch.2))

theorem edgeCandLists_entries_lt79_compute :
    (List.range 23).all (fun e =>
      (edgeCandLists.getD e []).all (fun ci => ci < 79)) = true := by
  decide +kernel

theorem mem_edgeCandLists_lt79 {e ci : Nat} (he : e < 23)
    (hmem : ci ∈ edgeCandLists.getD e []) : ci < 79 := by
  have hall := (List.all_eq_true.mp edgeCandLists_entries_lt79_compute) e (List.mem_range.mpr he)
  exact of_decide_eq_true ((List.all_eq_true.mp hall) ci hmem)

theorem validScalarNode_zero (target cov sh : Nat) (node : TreeScan.ONode) :
    ScalarTreeScan.validScalarNode 0 target node cov sh = false := rfl

theorem validScalarNode_succ (fuel target cov sh : Nat) (node : TreeScan.ONode) :
    ScalarTreeScan.validScalarNode (fuel+1) target node cov sh =
      (if cov == fullEdges then
        sh != target && node.status == 0 && node.pair == 255 && node.children.isEmpty
      else
        let pair := ctz23 (fullEdges ^^^ cov)
        let raw := TreeScan.calcOptions cov pair
        let opts := raw.filter fun ci => ScalarTreeScan.validScalarOption target sh ci
        node.pair == pair &&
          if opts.isEmpty then
            node.status == 0 && node.children.isEmpty
          else
            node.status == 2 && TreeScan.childKeys node.children == opts &&
            node.children.all fun ch =>
              ScalarTreeScan.validScalarNode fuel target ch.2
                (cov ||| (candEdges.getD ch.1 0))
                (sh + (ScalarTreeScan.candScalarShape.getD ch.1 0))) := rfl

theorem validNode_reflects_aux
    (target : Nat) : ∀ fuel : Nat, ∀ node : TreeScan.ONode, ∀ st : BitState,
    st.cov < 2^23 →
    ScalarTreeScan.validScalarNode fuel target node st.cov st.sh = true →
    ExactCoverTreeReflection.validTree (scalarOrder8Problem target) (scalarOrder8Viable target)
      chooseLeastUncovered fuel (reflectBitState st) (convertONode fuel node) = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro node st hcov hv
      rw [validScalarNode_zero] at hv
      contradiction
  | succ fuel ih =>
      intro node st hcov hv
      cases node with
      | mk status nodepair children =>
          rw [validScalarNode_succ] at hv
          by_cases hfulleq : st.cov = fullEdges
          · have hfullbool : (st.cov == fullEdges) = true := beq_iff_eq.mpr hfulleq
            rw [hfullbool] at hv
            obtain ⟨habc,hemptybool⟩ := Bool.and_eq_true_iff.mp hv
            obtain ⟨hab,hpairbool⟩ := Bool.and_eq_true_iff.mp habc
            obtain ⟨hshbool,hstatusbool⟩ := Bool.and_eq_true_iff.mp hab
            have hsh : st.sh ≠ target := bne_iff_ne.mp hshbool
            have hcovered : (reflectBitState st).covered = Finset.univ := by
              exact (edgeSetOfMask_eq_univ_iff_cov_eq_fullEdges hcov).mpr hfulleq
            have hchildrennil : children = [] := List.isEmpty_iff.mp hemptybool
            subst children
            simp [convertONode, ExactCoverTreeReflection.validTree, hcovered]
            exact hsh
          · have hfullbool : (st.cov == fullEdges) = false := by
              cases hb : (st.cov == fullEdges)
              · rfl
              · exact False.elim (hfulleq (beq_iff_eq.mp hb))
            rw [hfullbool] at hv
            let pair := ctz23 (fullEdges ^^^ st.cov)
            let raw := TreeScan.calcOptions st.cov pair
            let opts := raw.filter fun ci => ScalarTreeScan.validScalarOption target st.sh ci
            change (nodepair == pair &&
              if opts.isEmpty then
                status == 0 && children.isEmpty
              else
                status == 2 && TreeScan.childKeys children == opts &&
                children.all fun ch =>
                  ScalarTreeScan.validScalarNode fuel target ch.2
                    (st.cov ||| candEdges.getD ch.1 0)
                    (st.sh + ScalarTreeScan.candScalarShape.getD ch.1 0)) = true at hv
            obtain ⟨hpairnode,hbranch⟩ := Bool.and_eq_true_iff.mp hv
            have hcnotuniv : (reflectBitState st).covered ≠ Finset.univ := by
              intro hc
              exact hfulleq ((edgeSetOfMask_eq_univ_iff_cov_eq_fullEdges hcov).mp hc)
            by_cases hoptsEmpty : opts.isEmpty = true
            · rw [if_pos hoptsEmpty] at hbranch
              obtain ⟨hstatusleaf,hemptybool⟩ := Bool.and_eq_true_iff.mp hbranch
              have hchildrennil : children = [] := List.isEmpty_iff.mp hemptybool
              subst children
              have hoptsnil : opts = [] := List.isEmpty_iff.mp hoptsEmpty
              have hnoopt : ∀ c : Fin 79,
                  c ∉ options (scalarOrder8Problem target) (scalarOrder8Viable target)
                    chooseLeastUncovered (reflectBitState st) := by
                intro c hcopt
                have his := (mem_options_iff (scalarOrder8Problem target) (scalarOrder8Viable target)
                  chooseLeastUncovered (reflectBitState st) c).mp hcopt
                have hmemexec : c.val ∈ scalarExecOptions target st :=
                  (mem_scalarExecOptions_iff_isOption target st c hcov hfulleq).mpr his
                have hmemopts : c.val ∈ opts := hmemexec
                rw [hoptsnil] at hmemopts
                cases hmemopts
              have hoptsempty : options (scalarOrder8Problem target) (scalarOrder8Viable target)
                  chooseLeastUncovered (reflectBitState st) = ∅ :=
                Finset.eq_empty_iff_forall_notMem.mpr hnoopt
              have hcardzero : (options (scalarOrder8Problem target) (scalarOrder8Viable target)
                  chooseLeastUncovered (reflectBitState st)).card = 0 := by
                rw [hoptsempty]
                simp
              simp [convertONode, ExactCoverTreeReflection.validTree, hcnotuniv, hcardzero]
            · rw [if_neg hoptsEmpty] at hbranch
              obtain ⟨hstatkeys,hrec⟩ := Bool.and_eq_true_iff.mp hbranch
              obtain ⟨hstatus2,hkeysbeq⟩ := Bool.and_eq_true_iff.mp hstatkeys
              have hkeys : TreeScan.childKeys children = opts := beq_iff_eq.mp hkeysbeq
              obtain ⟨e0,he0⟩ := exists_chooseLeastUncovered_of_cov_ne_fullEdges st hcov hfulleq
              have hpairval : pair = e0.val := by
                dsimp [pair]
                exact ctz23_uncoveredMask_eq_chooseLeastUncovered st.cov st.inc st.sh e0 he0
              have hpairlt : pair < 23 := by
                rw [hpairval]
                exact e0.isLt
              have lt79_of_mem_opts : ∀ {ci : Nat}, ci ∈ opts → ci < 79 := by
                intro ci hci
                have hciRaw : ci ∈ raw := (List.mem_filter.mp hci).1
                have hciEdgeList : ci ∈ edgeCandLists.getD pair [] := by
                  have hz := (List.mem_filter.mp hciRaw).1
                  simpa [raw, TreeScan.calcOptions] using hz
                exact mem_edgeCandLists_lt79 hpairlt hciEdgeList
              have hoptsne : opts ≠ [] := by
                intro hz
                have hempt : opts.isEmpty = true := List.isEmpty_iff.mpr hz
                exact hoptsEmpty hempt
              obtain ⟨ci0,hci0⟩ := List.exists_mem_of_ne_nil opts hoptsne
              let c0 : Fin 79 := ⟨ci0,lt79_of_mem_opts hci0⟩
              have hc0memexec : c0.val ∈ scalarExecOptions target st := hci0
              have hc0opt : c0 ∈ options (scalarOrder8Problem target) (scalarOrder8Viable target)
                  chooseLeastUncovered (reflectBitState st) := by
                have his : IsOption (scalarOrder8Problem target) (scalarOrder8Viable target)
                    chooseLeastUncovered (reflectBitState st) c0 :=
                  (mem_scalarExecOptions_iff_isOption target st c0 hcov hfulleq).mp hc0memexec
                exact (mem_options_iff (scalarOrder8Problem target) (scalarOrder8Viable target)
                  chooseLeastUncovered (reflectBitState st) c0).mpr his
              have hcardne : ¬ (options (scalarOrder8Problem target) (scalarOrder8Viable target)
                  chooseLeastUncovered (reflectBitState st)).card = 0 := by
                have hpos : 0 < (options (scalarOrder8Problem target) (scalarOrder8Viable target)
                    chooseLeastUncovered (reflectBitState st)).card :=
                  Finset.card_pos.mpr ⟨c0,hc0opt⟩
                omega
              -- Reduce the semantic validator to its two branching obligations.
              simp [convertONode, ExactCoverTreeReflection.validTree, hcnotuniv, hcardne]
              constructor
              · -- recursive validity of every converted child
                intro a b hab
                have hvalidnodech := (List.all_eq_true.mp hrec) (a,b) hab
                have hcikeys : a ∈ TreeScan.childKeys children := by
                  rw [TreeScan.childKeys]
                  exact List.mem_map.mpr ⟨(a,b),hab,rfl⟩
                have hciopts : a ∈ opts := by
                  rw [← hkeys]
                  exact hcikeys
                have hcilt : a < 79 := lt79_of_mem_opts hciopts
                let cc : Fin 79 := fin79OfNat a
                have hccval : cc.val = a := fin79OfNat_val hcilt
                have hcovstep : (scalarBitStep st cc).cov < 2^23 := by
                  dsimp [scalarBitStep]
                  exact Nat.or_lt_two_pow hcov (candEdges_lt_two23 cc)
                have hvalidnodecc : ScalarTreeScan.validScalarNode fuel target b
                    (scalarBitStep st cc).cov (scalarBitStep st cc).sh = true := by
                  have hz := hvalidnodech
                  dsimp [scalarBitStep]
                  simpa [hccval] using hz
                have hih := ih b (scalarBitStep st cc) hcovstep hvalidnodecc
                have hsteprefl := reflectBitState_scalarBitStep target st cc
                rw [hsteprefl] at hih
                exact hih
              · -- every semantic option occurs as a converted child key
                intro c hcopt
                have his := (mem_options_iff (scalarOrder8Problem target) (scalarOrder8Viable target)
                  chooseLeastUncovered (reflectBitState st) c).mp hcopt
                have hmemexec : c.val ∈ scalarExecOptions target st :=
                  (mem_scalarExecOptions_iff_isOption target st c hcov hfulleq).mpr his
                have hmemopts : c.val ∈ opts := hmemexec
                have hmemkeys : c.val ∈ TreeScan.childKeys children := by
                  rw [hkeys]
                  exact hmemopts
                rw [TreeScan.childKeys, List.mem_map] at hmemkeys
                obtain ⟨ch,hchmem,hcfst⟩ := hmemkeys
                refine ⟨ch.1,⟨ch.2,hchmem⟩,?_⟩
                apply fin79OfNat_eq
                exact hcfst.symm

#print axioms Order8SemanticReflection.validNode_reflects_aux

end Order8SemanticReflection

namespace Order8SemanticReflection
open Order8BitDFS
open ExactCoverTreeReflection

theorem reflectBitState_zero :
    reflectBitState ⟨0,0,0⟩ = (⟨∅,0,0⟩ : State (Fin 23)) := by
  simp [reflectBitState, edgeSetOfMask]

theorem scalar_semantic_validTree_of_treeScan
    (target : Nat) (tree : TreeScan.ONode)
    (hvalid : ScalarTreeScan.validScalarTree target tree = true) :
    ExactCoverTreeReflection.validTree (scalarOrder8Problem target) (scalarOrder8Viable target)
      chooseLeastUncovered 32 (⟨∅,0,0⟩ : State (Fin 23))
      (convertONode 32 tree) = true := by
  have hz := validNode_reflects_aux target 32 tree ⟨0,0,0⟩ (by decide) hvalid
  rwa [reflectBitState_zero] at hz

theorem scalar_no_completion_of_order8_scan
    (target : Nat) (tree : TreeScan.ONode)
    (hviable : ViableSound (scalarOrder8Problem target) (scalarOrder8Viable target))
    (hvalid : ScalarTreeScan.validScalarTree target tree = true) :
    ¬ ∃ T, Completion (scalarOrder8Problem target) (⟨∅,0,0⟩ : State (Fin 23)) T := by
  have hsem := scalar_semantic_validTree_of_treeScan target tree hvalid
  exact treeSoundness (scalarOrder8Problem target) (scalarOrder8Viable target)
    chooseLeastUncovered hviable chooseLeastUncovered_sound
    32 (⟨∅,0,0⟩ : State (Fin 23)) (convertONode 32 tree) hsem

#print axioms Order8SemanticReflection.scalar_semantic_validTree_of_treeScan
#print axioms Order8SemanticReflection.scalar_no_completion_of_order8_scan

end Order8SemanticReflection

namespace Order8ScalarScanInstances
open Order8BitDFS
open ExactCoverTreeReflection
open Order8SemanticReflection

theorem no_completion_scalar_target0 :
    ¬ ∃ T, Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget0)
      (⟨∅,0,0⟩ : State (Fin 23)) T :=
  scalar_no_completion_of_order8_scan ScalarTreeScan.scalarTarget0 ScalarTreeScan.scalarTree0
    (scalarOrder8ViableSound ScalarTreeScan.scalarTarget0) ScalarTreeScan.scalarTree0_scan_valid

theorem no_completion_scalar_target1 :
    ¬ ∃ T, Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget1)
      (⟨∅,0,0⟩ : State (Fin 23)) T :=
  scalar_no_completion_of_order8_scan ScalarTreeScan.scalarTarget1 ScalarTreeScan.scalarTree1
    (scalarOrder8ViableSound ScalarTreeScan.scalarTarget1) ScalarTreeScan.scalarTree1_scan_valid

theorem no_completion_scalar_target2 :
    ¬ ∃ T, Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget2)
      (⟨∅,0,0⟩ : State (Fin 23)) T :=
  scalar_no_completion_of_order8_scan ScalarTreeScan.scalarTarget2 ScalarTreeScan.scalarTree2
    (scalarOrder8ViableSound ScalarTreeScan.scalarTarget2) ScalarTreeScan.scalarTree2_scan_valid

theorem no_completion_scalar_target3 :
    ¬ ∃ T, Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget3)
      (⟨∅,0,0⟩ : State (Fin 23)) T :=
  scalar_no_completion_of_order8_scan ScalarTreeScan.scalarTarget3 ScalarTreeScan.scalarTree3
    (scalarOrder8ViableSound ScalarTreeScan.scalarTarget3) ScalarTreeScan.scalarTree3_scan_valid

theorem no_completion_scalar_target4 :
    ¬ ∃ T, Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget4)
      (⟨∅,0,0⟩ : State (Fin 23)) T :=
  scalar_no_completion_of_order8_scan ScalarTreeScan.scalarTarget4 ScalarTreeScan.scalarTree4
    (scalarOrder8ViableSound ScalarTreeScan.scalarTarget4) ScalarTreeScan.scalarTree4_scan_valid

theorem no_completion_scalar_target5 :
    ¬ ∃ T, Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget5)
      (⟨∅,0,0⟩ : State (Fin 23)) T :=
  scalar_no_completion_of_order8_scan ScalarTreeScan.scalarTarget5 ScalarTreeScan.scalarTree5
    (scalarOrder8ViableSound ScalarTreeScan.scalarTarget5) ScalarTreeScan.scalarTree5_scan_valid

#print axioms no_completion_scalar_target0
#print axioms no_completion_scalar_target1
#print axioms no_completion_scalar_target2
#print axioms no_completion_scalar_target3
#print axioms no_completion_scalar_target4
#print axioms no_completion_scalar_target5

end Order8ScalarScanInstances
