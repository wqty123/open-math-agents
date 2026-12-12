import Order8PositiveExactCoverScan
import Order8SemanticInstance
import Mathlib.Tactic.IntervalCases

namespace Order8BitDFS
namespace PositiveScan

theorem length_candIncVec (ci : Nat) : (candIncVec ci).length = 8 := by
  simp [candIncVec]

theorem length_addVec_of_eq {xs ys : List Nat} (h : xs.length = ys.length) :
    (addVec xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [addVec]
      | cons y ys => simp at h
  | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
          simp [addVec, ih (by simpa using h)]

theorem getD_addVec_of_eq {xs ys : List Nat} (h : xs.length = ys.length) (i : Nat) :
    (addVec xs ys).getD i 0 = xs.getD i 0 + ys.getD i 0 := by
  induction xs generalizing ys i with
  | nil =>
      cases ys with
      | nil => simp [addVec]
      | cons y ys => simp at h
  | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
          cases i with
          | zero => simp [addVec]
          | succ i =>
              have hrec := ih (by simpa using h) i
              simpa [addVec] using hrec

theorem costNib_le_of_le_five {x y : Nat} (hxy : x ≤ y) (hy : y ≤ 5) :
    costNib x ≤ costNib y := by
  have hx : x ≤ 5 := le_trans hxy hy
  interval_cases x <;> interval_cases y <;> simp [costNib] at *

theorem incCostVec_le_of_componentwise {xs ys : List Nat}
    (hlen : xs.length = ys.length)
    (hle : ∀ i, xs.getD i 0 ≤ ys.getD i 0)
    (hbnd : ∀ i, ys.getD i 0 ≤ 5) :
    incCostVec xs ≤ incCostVec ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [incCostVec]
      | cons y ys => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have hlen' : xs.length = ys.length := by simpa using hlen
          have hheadle : x ≤ y := by
            simpa using hle 0
          have hheadbnd : y ≤ 5 := by
            simpa using hbnd 0
          have hhead : costNib x ≤ costNib y :=
            costNib_le_of_le_five hheadle hheadbnd
          have htail : incCostVec xs ≤ incCostVec ys := by
            apply ih hlen'
            · intro i
              simpa [List.getD_cons_succ] using hle (i+1)
            · intro i
              simpa [List.getD_cons_succ] using hbnd (i+1)
          dsimp [incCostVec] at htail ⊢
          simp [List.sum_cons] at htail ⊢
          omega


open Order8SemanticReflection

/-- Edge set of a kernel candidate row. -/

theorem list_eq_of_getD_eq {xs ys : List Nat}
    (hlen : xs.length = ys.length)
    (hpoint : ∀ i, xs.getD i 0 = ys.getD i 0) : xs = ys := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have hi := hpoint i
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at hi
  exact hi

def rowEdgeSet (c : Fin 79) : Finset (Fin 23) :=
  edgeSetOfMask (candEdges.getD c.val 0)

theorem rowEdgeSet_nonempty (c : Fin 79) : (rowEdgeSet c).Nonempty := by
  fin_cases c <;> decide

/-- Row-indexed partial exact-cover completion invariant.  `xs` is the explicit incidence
vector already accumulated along the executable search path, `q` the number of rows already
consumed, `totalq` the total number of rows in the original cover, and `finalInc` the final
incidence vector of that cover. -/
def RowCompletion (covered : Finset (Fin 23)) (xs : List Nat) (q totalq : Nat)
    (finalInc : List Nat) (T : Finset (Fin 79)) : Prop :=
  (∀ c ∈ T, Disjoint (rowEdgeSet c) covered) ∧
  (∀ c ∈ T, ∀ d ∈ T, c ≠ d → Disjoint (rowEdgeSet c) (rowEdgeSet d)) ∧
  covered ∪ T.biUnion rowEdgeSet = Finset.univ ∧
  q + T.card = totalq ∧
  xs.length = 8 ∧ finalInc.length = 8 ∧
  (∀ i, xs.getD i 0 + (∑ c ∈ T, (candIncVec c.val).getD i 0) = finalInc.getD i 0) ∧
  (∀ i, finalInc.getD i 0 ≤ 5) ∧
  incCostVec finalInc ≤ 23

theorem cost_step_le_final_of_RowCompletion
    (covered : Finset (Fin 23)) (xs : List Nat) (q totalq : Nat)
    (finalInc : List Nat) (T : Finset (Fin 79)) (c : Fin 79)
    (hcomp : RowCompletion covered xs q totalq finalInc T) (hcT : c ∈ T) :
    incCostVec (addVec xs (candIncVec c.val)) ≤ 23 := by
  rcases hcomp with ⟨_,_,_,_,hxlen,hflen,hinc,hbnd,hfcost⟩
  have hclen : (candIncVec c.val).length = 8 := length_candIncVec c.val
  have hxclen : xs.length = (candIncVec c.val).length := by omega
  have hsteplen : (addVec xs (candIncVec c.val)).length = finalInc.length := by
    rw [length_addVec_of_eq hxclen, hxlen, hflen]
  have hcostle : incCostVec (addVec xs (candIncVec c.val)) ≤ incCostVec finalInc := by
    apply incCostVec_le_of_componentwise hsteplen
    · intro i
      have hsplit : (candIncVec c.val).getD i 0 +
        (∑ d ∈ T.erase c, (candIncVec d.val).getD i 0) =
        ∑ d ∈ T, (candIncVec d.val).getD i 0 :=
        Finset.add_sum_erase T (fun d => (candIncVec d.val).getD i 0) hcT
      have hi := hinc i
      have hadd := getD_addVec_of_eq hxclen i
      omega
    · intro i
      exact hbnd i
  omega

theorem mem_calcVecOptions_of_RowCompletion
    (cov : Nat) (xs : List Nat) (q totalq : Nat)
    (finalInc : List Nat) (T : Finset (Fin 79)) (c : Fin 79) (e : Fin 23)
    (hcomp : RowCompletion (edgeSetOfMask cov) xs q totalq finalInc T)
    (hcT : c ∈ T) (heedge : e ∈ rowEdgeSet c) :
    c.val ∈ calcVecOptions cov e.val xs := by
  unfold calcVecOptions
  rw [List.mem_filter]
  constructor
  · have hbit : Nat.testBit (candEdges.getD c.val 0) e.val = true := by
      exact (mem_edgeSetOfMask _ _).mp heedge
    exact (mem_edgeCandList_iff_edge_bit e c).mpr hbit
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · have hdisj := hcomp.1 c hcT
      have hland : candEdges.getD c.val 0 &&& cov = 0 :=
        (disjoint_edgeSetOfMask_iff_land_eq_zero_of_le (candEdge_le_fullEdges c)).mp hdisj
      exact beq_iff_eq.mpr hland
    · apply decide_eq_true
      exact cost_step_le_final_of_RowCompletion
        (edgeSetOfMask cov) xs q totalq finalInc T c hcomp hcT

theorem rowCompletion_erase_step
    (covered : Finset (Fin 23)) (xs : List Nat) (q totalq : Nat)
    (finalInc : List Nat) (T : Finset (Fin 79)) (c : Fin 79)
    (hcomp : RowCompletion covered xs q totalq finalInc T) (hcT : c ∈ T) :
    RowCompletion (covered ∪ rowEdgeSet c) (addVec xs (candIncVec c.val)) (q+1) totalq
      finalInc (T.erase c) := by
  rcases hcomp with ⟨hdisjCovered,hpair,hunion,hq,hxlen,hflen,hinc,hbnd,hfcost⟩
  have hsplit_union : rowEdgeSet c ∪ (T.erase c).biUnion rowEdgeSet =
      T.biUnion rowEdgeSet := by
    conv_rhs => rw [← Finset.insert_erase hcT]
    rw [Finset.biUnion_insert]
  constructor
  · intro d hd
    have hdT : d ∈ T := (Finset.mem_erase.mp hd).2
    have hdne : d ≠ c := (Finset.mem_erase.mp hd).1
    have hdc : Disjoint (rowEdgeSet d) covered := hdisjCovered d hdT
    have hdc2 : Disjoint (rowEdgeSet d) (rowEdgeSet c) := hpair d hdT c hcT hdne
    exact Finset.disjoint_union_right.mpr ⟨hdc,hdc2⟩
  constructor
  · intro a ha b hb hne
    exact hpair a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 hne
  constructor
  · rw [Finset.union_assoc, hsplit_union]
    exact hunion
  constructor
  · have hcard : (T.erase c).card = T.card - 1 := Finset.card_erase_of_mem hcT
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨c,hcT⟩
    omega
  constructor
  · rw [length_addVec_of_eq]
    exact hxlen
    rw [hxlen, length_candIncVec]
  constructor
  · exact hflen
  constructor
  · intro i
    have hsplit : (candIncVec c.val).getD i 0 +
        (∑ d ∈ T.erase c, (candIncVec d.val).getD i 0) =
        ∑ d ∈ T, (candIncVec d.val).getD i 0 :=
      Finset.add_sum_erase T (fun d => (candIncVec d.val).getD i 0) hcT
    have hi := hinc i
    have hxclen : xs.length = (candIncVec c.val).length := by
      rw [hxlen, length_candIncVec]
    have hadd := getD_addVec_of_eq hxclen i
    omega
  constructor
  · exact hbnd
  · exact hfcost


/-- Semantic soundness of a validated positive exact-cover tree.  Any row-indexed completion
following the tree reaches a full-cover leaf, whose compressed arithmetic facts are exactly the
cost/support consequences claimed for the final cover. -/
theorem positive_scan_sound :
    ∀ fuel cov xs q node totalq finalInc T,
      validNode fuel cov xs q node = true →
      RowCompletion (edgeSetOfMask cov) xs q totalq finalInc T →
      22 ≤ incCostVec finalInc ∧ incSupportVec totalq finalInc ≤ 11 := by
  intro fuel
  induction fuel with
  | zero =>
      intro cov xs q node totalq finalInc T hv hcomp
      rw [validNode.eq_1] at hv
      simp at hv
  | succ fuel ih =>
      intro cov xs q node totalq finalInc T hv hcomp
      cases node with
      | mk status pair chs =>
          rw [validNode.eq_2] at hv
          by_cases hcfull : cov = fullEdges
          · have hcovbool : (cov == fullEdges) = true := beq_iff_eq.mpr hcfull
            rw [hcovbool] at hv
            simp [TreeScan.ONode.status, TreeScan.ONode.pair, TreeScan.ONode.children] at hv
            have hleafbool := hv
            have hcovereduniv : edgeSetOfMask cov = Finset.univ := by
              rw [hcfull]
              exact edgeSetOfMask_fullEdges
            have hTempty : T = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro c hcT
              obtain ⟨e,he⟩ := rowEdgeSet_nonempty c
              have hdisj := hcomp.1 c hcT
              have hecov : e ∈ edgeSetOfMask cov := by
                rw [hcovereduniv]
                exact Finset.mem_univ e
              exact (Finset.disjoint_left.mp hdisj) he hecov
            have hqeq : q = totalq := by
              have hq := hcomp.2.2.2.1
              rw [hTempty] at hq
              simp at hq
              exact hq
            have hxsfin : xs = finalInc := by
              have hpoint : ∀ i, xs.getD i 0 = finalInc.getD i 0 := by
                intro i
                have hi := hcomp.2.2.2.2.2.2.1 i
                rw [hTempty] at hi
                simp at hi
                exact hi
              have hlen : xs.length = finalInc.length := by
                rw [hcomp.2.2.2.2.1, hcomp.2.2.2.2.2.1]
              exact list_eq_of_getD_eq hlen hpoint
            have hci22 : 22 ≤ incCostVec xs := hv.1.2
            have hlow : incSupportVec q xs ≤ 11 := hv.2
            constructor
            · rw [← hxsfin]
              exact hci22
            · rw [← hxsfin, ← hqeq]
              exact hlow
          · have hcovbool : (cov == fullEdges) = false := by
              cases hb : cov == fullEdges
              · rfl
              · exact False.elim (hcfull (beq_iff_eq.mp hb))
            rw [hcovbool] at hv
            simp [TreeScan.ONode.status, TreeScan.ONode.pair, TreeScan.ONode.children] at hv
            rcases hv with ⟨⟨hpairlt,hbitfalse⟩,hbranch⟩
            let e : Fin 23 := ⟨pair,of_decide_eq_true hpairlt⟩
            have henotcov : e ∉ edgeSetOfMask cov := by
              intro hm
              have hbittrue : cov.testBit pair = true := (mem_edgeSetOfMask cov e).mp hm
              rw [hbitfalse] at hbittrue
              simp at hbittrue
            have heunion : e ∈ edgeSetOfMask cov ∪ T.biUnion rowEdgeSet := by
              rw [hcomp.2.2.1]
              exact Finset.mem_univ e
            have heT : e ∈ T.biUnion rowEdgeSet := by
              rcases Finset.mem_union.mp heunion with hcov | hT
              · exact False.elim (henotcov hcov)
              · exact hT
            obtain ⟨c,hcT,heedge⟩ := Finset.mem_biUnion.mp heT
            have hcopt : c.val ∈ calcVecOptions cov pair xs :=
              mem_calcVecOptions_of_RowCompletion cov xs q totalq finalInc T c e
                hcomp hcT heedge
            by_cases hnil : calcVecOptions cov pair xs = []
            · rw [if_pos hnil] at hbranch
              rw [hnil] at hcopt
              simp at hcopt
            · rw [if_neg hnil] at hbranch
              have hkeys : TreeScan.childKeys chs = calcVecOptions cov pair xs :=
                hbranch.1.2
              have hall : ∀ a b, (a,b) ∈ chs →
                  validNode fuel (cov ||| candEdges.getD a 0)
                    (addVec xs (candIncVec a)) (q+1) b = true := hbranch.2
              have hckeys : c.val ∈ TreeScan.childKeys chs := by
                rw [hkeys]
                exact hcopt
              unfold TreeScan.childKeys at hckeys
              rcases List.mem_map.mp hckeys with ⟨ch,hchmem,hfst⟩
              have hchval := hall ch.1 ch.2 hchmem
              have hfstval : ch.1 = c.val := hfst
              have hstep0 := rowCompletion_erase_step
                (edgeSetOfMask cov) xs q totalq finalInc T c hcomp hcT
              have hstep : RowCompletion
                  (edgeSetOfMask (cov ||| candEdges.getD c.val 0))
                  (addVec xs (candIncVec c.val)) (q+1) totalq finalInc (T.erase c) := by
                rw [edgeSetOfMask_lor]
                exact hstep0
              rw [← hfstval] at hstep
              exact ih (cov ||| candEdges.getD ch.1 0)
                (addVec xs (candIncVec ch.1)) (q+1) ch.2 totalq finalInc
                (T.erase c) hchval hstep


/-- Root specialization for the generated positive certificate tree. -/
theorem positiveTree_sound
    (totalq : Nat) (finalInc : List Nat) (T : Finset (Fin 79))
    (hcomp : RowCompletion (edgeSetOfMask 0) (List.replicate 8 0) 0 totalq finalInc T) :
    22 ≤ incCostVec finalInc ∧ incSupportVec totalq finalInc ≤ 11 :=
  positive_scan_sound 32 0 (List.replicate 8 0) 0 positiveTree totalq finalInc T
    positive_tree_valid hcomp

#print axioms positive_scan_sound
#print axioms positiveTree_sound

end PositiveScan
end Order8BitDFS
