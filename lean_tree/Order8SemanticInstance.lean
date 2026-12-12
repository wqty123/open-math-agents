import Order8LowcliqueKernelCert
import ExactCoverTreeReflection
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases

/-!
# Order-8 exact-cover semantic instance

This file instantiates the generic exact-cover reflection interface with the 23 edges and 79
candidate cliques of the order-8 lowclique certificate.  It is the first bitmask-to-semantics
layer; executable-tree reflection and viability soundness are separate later obligations.
-/

namespace Order8SemanticReflection

open Order8BitDFS ExactCoverTreeReflection

/-- Semantic edge set represented by a 23-bit edge mask. -/
def edgeSetOfMask (mask : Nat) : Finset (Fin 23) :=
  Finset.univ.filter fun e => Nat.testBit mask e.val = true

/-- The order-8 exact-cover problem for one packed target shape vector. -/
def order8Problem (target : Nat) : Problem (Fin 23) (Fin 79) where
  edgeSet c := edgeSetOfMask (candEdges.getD c.val 0)
  shape c := candShapeAdd.getD c.val 0
  shapeVec c i := anib (candShapeAdd.getD c.val 0) i
  targetVec i := anib target i
  shapeVec_eq_digit := by
    intro c i
    rfl
  targetVec_eq_digit := by
    intro i
    rfl
  targetVec_lt_base := by
    intro i
    exact Nat.mod_lt _ (by decide)
  aux c := candIncAdd.getD c.val 0
  auxVec c i := anib (candIncAdd.getD c.val 0) i
  auxBound _ := 5
  auxVec_eq_digit := by
    intro c i
    rfl
  auxBound_lt_base := by
    intro i
    decide
  auxValid x := incOk x = true ∧ lcost x ≤ 23
  target := target
  edge_nonempty := by
    intro c
    fin_cases c <;> decide

lemma mem_edgeSetOfMask (mask : Nat) (e : Fin 23) :
    e ∈ edgeSetOfMask mask ↔ Nat.testBit mask e.val = true := by
  simp [edgeSetOfMask]

/-- Edge-set semantics of bitwise union. -/
theorem edgeSetOfMask_lor (a b : Nat) :
    edgeSetOfMask (a ||| b) = edgeSetOfMask a ∪ edgeSetOfMask b := by
  ext e
  rw [mem_edgeSetOfMask, Nat.testBit_lor]
  simp [mem_edgeSetOfMask, Bool.or_eq_true]

/-- If two masks are bitwise disjoint, their semantic edge sets are disjoint. -/
theorem disjoint_edgeSetOfMask_of_land_eq_zero {a b : Nat} (h : a &&& b = 0) :
    Disjoint (edgeSetOfMask a) (edgeSetOfMask b) := by
  apply Finset.disjoint_left.mpr
  intro e ha hb
  have ha' : Nat.testBit a e.val = true := (mem_edgeSetOfMask a e).mp ha
  have hb' : Nat.testBit b e.val = true := (mem_edgeSetOfMask b e).mp hb
  have hbit : Nat.testBit (a &&& b) e.val = true := by
    rw [Nat.testBit_land, ha', hb']
    rfl
  rw [h] at hbit
  simp at hbit

#print axioms edgeSetOfMask_lor
#print axioms disjoint_edgeSetOfMask_of_land_eq_zero

/-- Currently uncovered semantic edges. -/
def uncoveredEdges (st : State (Fin 23)) : Finset (Fin 23) :=
  Finset.univ.filter fun e => e ∉ st.covered

/-- Least currently uncovered edge, the semantic counterpart of the executable `ctz23` rule. -/
noncomputable def chooseLeastUncovered (st : State (Fin 23)) : Option (Fin 23) := by
  classical
  exact if h : (uncoveredEdges st).Nonempty then
    some ((uncoveredEdges st).min' h)
  else none

theorem chooseLeastUncovered_sound : ChooseOracle chooseLeastUncovered := by
  constructor
  · intro st e he
    classical
    unfold chooseLeastUncovered at he
    by_cases hne : (uncoveredEdges st).Nonempty
    · rw [dif_pos hne] at he
      have hmem : e ∈ uncoveredEdges st := by
        have hmin : (uncoveredEdges st).min' hne = e := Option.some.inj he
        rw [← hmin]
        exact Finset.min'_mem _ _
      exact (Finset.mem_filter.mp hmem).2
    · rw [dif_neg hne] at he
      cases he
  · intro st hnone
    classical
    unfold chooseLeastUncovered at hnone
    by_cases hne : (uncoveredEdges st).Nonempty
    · rw [dif_pos hne] at hnone
      cases hnone
    · rw [dif_neg hne] at hnone
      apply Finset.eq_univ_of_forall
      intro e
      by_contra henot
      have hmem : e ∈ uncoveredEdges st := by
        simp [uncoveredEdges, henot]
      exact hne ⟨e,hmem⟩

#print axioms chooseLeastUncovered_sound

/-- Low bits of the all-ones 23-edge mask. -/
theorem fullEdges_testBit_of_lt (i : Nat) (hi : i < 23) :
    fullEdges.testBit i = true := by
  unfold fullEdges
  interval_cases i <;> decide

/-- Below bit 23, xor with `fullEdges` exactly complements coverage bits. -/
theorem fullEdges_xor_testBit_of_lt (cov i : Nat) (hi : i < 23) :
    (fullEdges ^^^ cov).testBit i = !(cov.testBit i) := by
  rw [Nat.testBit_xor, fullEdges_testBit_of_lt i hi]
  cases cov.testBit i <;> rfl

#print axioms fullEdges_xor_testBit_of_lt

/-- Every candidate edge mask is contained in the 23 edge bits. -/
theorem candEdges_all_le_fullEdges :
    candEdges.all (fun x => x ≤ fullEdges) = true := by
  decide +kernel

#print axioms candEdges_all_le_fullEdges

/-- For masks bounded by the 23 edge bits, semantic disjointness is exactly bitwise disjointness. -/
theorem disjoint_edgeSetOfMask_iff_land_eq_zero_of_le {a b : Nat} (ha : a ≤ fullEdges) :
    Disjoint (edgeSetOfMask a) (edgeSetOfMask b) ↔ a &&& b = 0 := by
  constructor
  · intro hd
    by_contra hne
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hne
    have habit : (a.testBit i && b.testBit i) = true := by
      rw [← Nat.testBit_land]
      exact hi
    have haboth := Bool.and_eq_true_iff.mp habit
    have ha_i : a.testBit i = true := haboth.1
    have hb_i : b.testBit i = true := haboth.2
    by_cases hilow : i < 23
    · let e : Fin 23 := ⟨i,hilow⟩
      have hmema : e ∈ edgeSetOfMask a := (mem_edgeSetOfMask a e).mpr ha_i
      have hmemb : e ∈ edgeSetOfMask b := (mem_edgeSetOfMask b e).mpr hb_i
      exact (Finset.disjoint_left.mp hd) hmema hmemb
    · have hi23 : 23 ≤ i := Nat.le_of_not_lt hilow
      have hfull : fullEdges < 2^23 := by decide
      have ha23 : a < 2^23 := lt_of_le_of_lt ha hfull
      have hpow : 2^23 ≤ 2^i := Nat.pow_le_pow_right (by decide) hi23
      have hai : a < 2^i := lt_of_lt_of_le ha23 hpow
      have hfalse : a.testBit i = false := Nat.testBit_eq_false_of_lt hai
      rw [ha_i] at hfalse
      simp at hfalse
  · exact disjoint_edgeSetOfMask_of_land_eq_zero

#print axioms disjoint_edgeSetOfMask_iff_land_eq_zero_of_le


/-- Bit zero test used by the executable trailing-zero scan. -/
lemma land_one_eq_testBit_zero (z : Nat) : (z &&& 1 = 1) ↔ z.testBit 0 = true := by
  have h : z &&& 1 = z % 2 := by
    rw [Nat.land_comm z 1]
    exact Nat.one_and_eq_mod_two z
  rw [h, Nat.testBit_zero]
  simp

lemma shift_land_one_eq_testBit (x i : Nat) :
    ((x >>> i) &&& 1 = 1) ↔ x.testBit i = true := by
  rw [land_one_eq_testBit_zero]
  rw [Nat.testBit_shiftRight (i:=i) (j:=0) x]
  simp

/-- Correctness of the bounded trailing-zero scan: either it exhausts its fuel and returns the
end position, or it returns a set bit strictly before the end and all scanned earlier bits are
clear. -/
theorem ctzStep_spec :
    ∀ fuel x acc,
      (ctzStep fuel x acc = acc + fuel ∧
       ∀ i, acc ≤ i → i < acc + fuel → x.testBit i = false) ∨
      (ctzStep fuel x acc < acc + fuel ∧
       x.testBit (ctzStep fuel x acc) = true ∧
       ∀ i, acc ≤ i → i < ctzStep fuel x acc → x.testBit i = false) := by
  intro fuel
  induction fuel with
  | zero =>
      intro x acc
      left
      refine ⟨rfl,?_⟩
      intro i hi hiend
      omega
  | succ fuel ih =>
      intro x acc
      unfold ctzStep
      by_cases hb : ((x >>> acc) &&& 1) = 1
      · rw [if_pos hb]
        right
        have hbit : x.testBit acc = true := (shift_land_one_eq_testBit x acc).mp hb
        refine ⟨by omega, hbit, ?_⟩
        intro i hiacc hlt
        omega
      · rw [if_neg hb]
        have hfalse : x.testBit acc = false := by
          cases ht : x.testBit acc with
          | false => rfl
          | true =>
              exact False.elim (hb ((shift_land_one_eq_testBit x acc).mpr ht))
        specialize ih x (acc+1)
        rcases ih with ⟨hend,hnone⟩ | ⟨hlt,hbit,hprev⟩
        · left
          refine ⟨by omega,?_⟩
          intro i hiacc hltend
          by_cases hi0 : i = acc
          · rw [hi0]
            exact hfalse
          · exact hnone i (by omega) (by omega)
        · right
          refine ⟨by omega,hbit,?_⟩
          intro i hiacc hlti
          by_cases hi0 : i = acc
          · rw [hi0]
            exact hfalse
          · exact hprev i (by omega) hlti


/-- The executable 23-bit trailing-zero scan returns a set bit whenever it returns an edge index. -/
theorem ctz23_bit_of_lt (x : Nat) (h : ctz23 x < 23) :
    x.testBit (ctz23 x) = true ∧
    ∀ i, i < ctz23 x → x.testBit i = false := by
  have h0 : ctzStep 23 x 0 < 23 := by
    simpa [ctz23] using h
  have hs := ctzStep_spec 23 x 0
  rcases hs with hend | hgood
  · omega
  · exact ⟨hgood.2.1, fun i hi => hgood.2.2 i (Nat.zero_le i) hi⟩

#print axioms ctz23_bit_of_lt

/-- If the executable scan returns 23, there are no set bits in the 23 scanned edge positions. -/
theorem ctz23_eq_twenty_three_no_low_bits (x : Nat) (h : ctz23 x = 23) :
    ∀ i, i < 23 → x.testBit i = false := by
  have hstep : ctzStep 23 x 0 = 23 := by
    simpa [ctz23] using h
  have hs := ctzStep_spec 23 x 0
  rcases hs with ⟨hend,hnone⟩ | ⟨hlt,hbit,hprev⟩
  · intro i hi
    exact hnone i (Nat.zero_le i) hi
  · omega

#print axioms ctz23_eq_twenty_three_no_low_bits


/-- Row-indexed form of the candidate-mask bound. -/
theorem candEdges_rows_le_fullEdges :
    (List.range 79).all (fun i => candEdges.getD i 0 ≤ fullEdges) = true := by
  decide +kernel

theorem candEdge_le_fullEdges (c : Fin 79) :
    candEdges.getD c.val 0 ≤ fullEdges := by
  exact of_decide_eq_true ((List.all_eq_true.mp candEdges_rows_le_fullEdges) c.val (List.mem_range.mpr c.isLt))

#print axioms candEdge_le_fullEdges

/-- Entries of every executable per-edge candidate list are valid candidate indices. -/
theorem edgeCandLists_entries_lt79 :
    edgeCandLists.all (fun xs => xs.all fun ci => ci < 79) = true := by
  decide +kernel

lemma memNat_iff_mem (xs : List Nat) (a : Nat) :
    memNat xs a = true ↔ a ∈ xs := by
  constructor
  · intro h
    obtain ⟨x,hx,hxa⟩ := List.any_eq_true.mp h
    have hxeq : x = a := by
      exact beq_iff_eq.mp hxa
    rw [← hxeq]
    exact hx
  · intro h
    apply List.any_eq_true.mpr
    exact ⟨a,h,beq_self_eq_true a⟩

/-- Semantic membership form of executable per-edge candidate membership. -/
theorem mem_edgeCandList_iff_mem (e : Fin 23) (ci : Nat) :
    memNat (edgeCandLists.getD e.val []) ci = true ↔
      ci ∈ edgeCandLists.getD e.val [] := by
  exact memNat_iff_mem _ _

#print axioms edgeCandLists_entries_lt79
#print axioms memNat_iff_mem

/-- Reflected form of the kernel-validated per-edge candidate table: a candidate is in the
list for edge `e` iff its semantic edge mask actually contains `e`. -/
theorem mem_edgeCandList_iff_edge_bit (e : Fin 23) (c : Fin 79) :
    c.val ∈ edgeCandLists.getD e.val [] ↔
      Nat.testBit (candEdges.getD c.val 0) e.val = true := by
  have htable := edge_candidate_lists_valid.2.2
  have he := (List.all_eq_true.mp htable) e.val (List.mem_range.mpr e.isLt)
  have hci := (List.all_eq_true.mp he) c.val (List.mem_range.mpr c.isLt)
  have hboth : memNat (edgeCandLists.getD e.val []) c.val =
      Nat.testBit (candEdges.getD c.val 0) e.val := beq_iff_eq.mp hci
  constructor
  · intro hm
    have hmemtrue : memNat (edgeCandLists.getD e.val []) c.val = true :=
      (memNat_iff_mem _ _).mpr hm
    rw [← hboth]
    exact hmemtrue
  · intro hbit
    apply (memNat_iff_mem _ _).mp
    rw [hboth]
    exact hbit

#print axioms mem_edgeCandList_iff_edge_bit

/-- Executable bitmask state used by the order-8 search trees. -/
structure BitState where
  cov : Nat
  inc : Nat
  sh : Nat

/-- Reflection of an executable bitmask state into the semantic exact-cover state. -/
def reflectBitState (st : BitState) : State (Fin 23) :=
  { covered := edgeSetOfMask st.cov
    shapeAcc := st.sh
    auxAcc := st.inc }

/-- The executable `ctz23` first-uncovered-edge choice agrees with the semantic least
uncovered edge on any reflected bitmask state. -/
theorem chooseLeastUncovered_reflect_eq_ctz (st : BitState)
    (hlt : ctz23 (fullEdges ^^^ st.cov) < 23) :
    chooseLeastUncovered (reflectBitState st) =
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
  have he0uncovered : e0 ∈ uncoveredEdges (reflectBitState st) := by
    change e0 ∈ Finset.univ.filter (fun e => e ∉ (reflectBitState st).covered)
    rw [Finset.mem_filter]
    constructor
    · exact Finset.mem_univ e0
    · intro hcovmem
      have hbittrue : st.cov.testBit e0.val = true :=
        (mem_edgeSetOfMask st.cov e0).mp hcovmem
      rw [hbittrue] at hcovrfalse
      simp at hcovrfalse
  have hnonempty : (uncoveredEdges (reflectBitState st)).Nonempty := ⟨e0,he0uncovered⟩
  have hmin : (uncoveredEdges (reflectBitState st)).min' hnonempty = e0 := by
    rw [Finset.min'_eq_iff]
    constructor
    · exact he0uncovered
    · intro e he
      have he' : e ∈ Finset.univ.filter (fun x => x ∉ (reflectBitState st).covered) := by
        simpa [uncoveredEdges] using he
      have henotcov : e ∉ (reflectBitState st).covered :=
        (Finset.mem_filter.mp he').2
      have hcovefalse : st.cov.testBit e.val = false := by
        cases hcb : st.cov.testBit e.val
        · rfl
        · have hmem : e ∈ (reflectBitState st).covered :=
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
  unfold chooseLeastUncovered
  rw [dif_pos hnonempty]
  exact congrArg some hmin

#print axioms chooseLeastUncovered_reflect_eq_ctz

/-- The exact arithmetic/geometric viability filter used by the executable scan, lifted to a
semantic state.  `auxAcc` is the packed per-core-vertex incidence vector. -/
def order8Viable (target : Nat) (st : State (Fin 23)) (c : Fin 79) : Bool :=
  let inc' := st.auxAcc + candIncAdd.getD c.val 0
  let sh' := st.shapeAcc + candShapeAdd.getD c.val 0
  incOk inc' && lcost inc' ≤ 23 && TreeScan.shapeLe sh' target

theorem shapeNib_eq_anib (x i : Nat) :
    TreeScan.shapeNib x i = anib x i := by
  unfold TreeScan.shapeNib
  exact bitwise_nib_eq_anib x i

theorem incNib_eq_anib (x i : Nat) :
    Order8BitDFS.nib x i = anib x i := by
  unfold Order8BitDFS.nib
  exact bitwise_nib_eq_anib x i

/-- Shape pruning is sound for every candidate of a semantic completion. -/
theorem shapeLe_step_of_completion
    (target : Nat) (st : State (Fin 23)) (T : Finset (Fin 79)) (c : Fin 79)
    (hcomp : Completion (order8Problem target) st T) (hcT : c ∈ T) :
    TreeScan.shapeLe (st.shapeAcc + candShapeAdd.getD c.val 0) target = true := by
  have hd (i : Nat) :
      TreeScan.shapeNib (st.shapeAcc + candShapeAdd.getD c.val 0) i ≤
        TreeScan.shapeNib target i := by
    rw [shapeNib_eq_anib, shapeNib_eq_anib]
    exact step_shape_digit_le_target_of_completion
      (order8Problem target) st T c hcomp hcT i
  unfold TreeScan.shapeLe
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hd 0, hd 1⟩, hd 2⟩, hd 3⟩, hd 4⟩, hd 5⟩, hd 6⟩, hd 7⟩, hd 8⟩

#print axioms shapeLe_step_of_completion

/-- Incidence-cap pruning is sound for every candidate of a semantic completion. -/
theorem incOk_step_of_completion
    (target : Nat) (st : State (Fin 23)) (T : Finset (Fin 79)) (c : Fin 79)
    (hcomp : Completion (order8Problem target) st T) (hcT : c ∈ T) :
    incOk (st.auxAcc + candIncAdd.getD c.val 0) = true := by
  have hd (i : Nat) :
      Order8BitDFS.nib (st.auxAcc + candIncAdd.getD c.val 0) i ≤ 5 := by
    rw [incNib_eq_anib]
    exact step_aux_digit_le_bound_of_completion
      (order8Problem target) st T c hcomp hcT i
  unfold incOk
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨hd 0, hd 1⟩, hd 2⟩, hd 3⟩, hd 4⟩, hd 5⟩, hd 6⟩, hd 7⟩

#print axioms incOk_step_of_completion

theorem costNib_mono {a b : Nat} (h : a ≤ b) : costNib a ≤ costNib b := by
  by_cases ha3 : a ≤ 3
  · have ha : costNib a = 2 := by
      unfold costNib
      rw [if_pos ha3]
    have hb : 2 ≤ costNib b := by
      unfold costNib
      by_cases hb3 : b ≤ 3
      · rw [if_pos hb3]
      · rw [if_neg hb3]
        split <;> omega
    omega
  · by_cases ha4 : a = 4
    · have ha : costNib a = 5 := by
        unfold costNib
        rw [if_neg ha3, if_pos ha4]
      have hb : 5 ≤ costNib b := by
        unfold costNib
        by_cases hb3 : b ≤ 3
        · rw [if_pos hb3]
          omega
        · rw [if_neg hb3]
          split <;> omega
      omega
    · have ha5 : 5 ≤ a := by omega
      have hb5 : 5 ≤ b := le_trans ha5 h
      have ha : costNib a = 9 := by
        unfold costNib
        rw [if_neg ha3, if_neg ha4]
      have hbne4 : ¬ b = 4 := by omega
      have hb3 : ¬ b ≤ 3 := by omega
      have hb : costNib b = 9 := by
        unfold costNib
        rw [if_neg hb3, if_neg hbne4]
      omega

/-- Each incidence digit of a partial step is below the corresponding final completion digit. -/
theorem step_aux_digit_le_total_digit_of_completion
    (target : Nat) (st : State (Fin 23)) (T : Finset (Fin 79)) (c : Fin 79)
    (hcomp : Completion (order8Problem target) st T) (hcT : c ∈ T) (i : Nat) :
    Order8BitDFS.nib (st.auxAcc + candIncAdd.getD c.val 0) i ≤
      Order8BitDFS.nib (st.auxAcc + ∑ x ∈ T, candIncAdd.getD x.val 0) i := by
  rw [incNib_eq_anib, incNib_eq_anib]
  let P := order8Problem target
  have hauxvec : ∀ i, anib st.auxAcc i + (∑ c ∈ T, P.auxVec c i) ≤ P.auxBound i := by
    rcases hcomp with ⟨_,_,_,_,_,_,hauxvec⟩
    exact hauxvec
  have hstep := step_aux_digit_eq_of_completion P st T c hcomp hcT i
  have htotal := anib_finset_sum_of_digitwise_bounded
    P.aux P.auxVec P.auxVec_eq_digit P.auxBound P.auxBound_lt_base st.auxAcc T hauxvec i
  have hsplit : P.auxVec c i + (∑ x ∈ T.erase c, P.auxVec x i) =
      ∑ x ∈ T, P.auxVec x i :=
    Finset.add_sum_erase T (fun x => P.auxVec x i) hcT
  change anib (st.auxAcc + P.aux c) i ≤
    anib (st.auxAcc + ∑ x ∈ T, P.aux x) i
  rw [hstep, htotal]
  omega

/-- Packed incidence cost is monotone along a semantic completion. -/
theorem lcost_step_le_total_of_completion
    (target : Nat) (st : State (Fin 23)) (T : Finset (Fin 79)) (c : Fin 79)
    (hcomp : Completion (order8Problem target) st T) (hcT : c ∈ T) :
    lcost (st.auxAcc + candIncAdd.getD c.val 0) ≤
      lcost (st.auxAcc + ∑ x ∈ T, candIncAdd.getD x.val 0) := by
  have hd (i : Nat) := costNib_mono
    (step_aux_digit_le_total_digit_of_completion target st T c hcomp hcT i)
  have h0 := hd 0
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  have h4 := hd 4
  have h5 := hd 5
  have h6 := hd 6
  have h7 := hd 7
  unfold lcost
  omega

/-- Cost pruning is sound for every candidate of a semantic completion. -/
theorem lcost_step_le23_of_completion
    (target : Nat) (st : State (Fin 23)) (T : Finset (Fin 79)) (c : Fin 79)
    (hcomp : Completion (order8Problem target) st T) (hcT : c ∈ T) :
    lcost (st.auxAcc + candIncAdd.getD c.val 0) ≤ 23 := by
  have hcosttotal : lcost (st.auxAcc + ∑ x ∈ T, candIncAdd.getD x.val 0) ≤ 23 := by
    rcases hcomp with ⟨_,_,_,_,hauxValid,_,_⟩
    exact hauxValid.2
  exact le_trans (lcost_step_le_total_of_completion target st T c hcomp hcT) hcosttotal

#print axioms lcost_step_le23_of_completion

/-- Full viability soundness for the order-8 exact-cover arithmetic filter. -/
theorem order8ViableSound (target : Nat) :
    ViableSound (order8Problem target) (order8Viable target) := by
  intro st T c hcomp hcT
  unfold order8Viable
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨incOk_step_of_completion target st T c hcomp hcT,
    lcost_step_le23_of_completion target st T c hcomp hcT⟩,
    shapeLe_step_of_completion target st T c hcomp hcT⟩

#print axioms order8ViableSound

/-- Any bit at or above position 23 is clear in a mask bounded by `fullEdges`. -/
theorem testBit_false_of_le_fullEdges_of_ge23 {x i : Nat}
    (hx : x ≤ fullEdges) (hi : 23 ≤ i) :
    x.testBit i = false := by
  have hfull : fullEdges < 2^23 := by decide
  have hpow : 2^23 ≤ 2^i := Nat.pow_le_pow_right (by decide) hi
  exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (lt_of_le_of_lt hx hfull) hpow)

/-- Bitwise-or of masks bounded by the 23 edge bits stays within those bits. -/
theorem lor_le_fullEdges_of_le {a b : Nat}
    (ha : a ≤ fullEdges) (hb : b ≤ fullEdges) :
    a ||| b ≤ fullEdges := by
  by_contra hnot
  have hge : 2^23 ≤ a ||| b := by
    have hf : fullEdges + 1 = 2^23 := by decide
    omega
  have hdivpos : 0 < (a ||| b) / 2^23 := Nat.div_pos hge (by decide)
  have hshiftne : (a ||| b) >>> 23 ≠ 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  obtain ⟨j,hj⟩ := Nat.exists_testBit_of_ne_zero hshiftne
  have hbit23j : (a ||| b).testBit (23 + j) = true := by
    have hshift := hj
    rw [Nat.testBit_shiftRight] at hshift
    exact hshift
  have hbits := congrArg id hbit23j
  rw [Nat.testBit_lor] at hbits
  have ha23j : a.testBit (23 + j) = false :=
    testBit_false_of_le_fullEdges_of_ge23 ha (Nat.le_add_right 23 j)
  have hb23j : b.testBit (23 + j) = false :=
    testBit_false_of_le_fullEdges_of_ge23 hb (Nat.le_add_right 23 j)
  rw [ha23j,hb23j] at hbits
  simp at hbits

#print axioms lor_le_fullEdges_of_le

/-- The full edge mask represents the whole 23-edge universe. -/
theorem edgeSetOfMask_fullEdges :
    edgeSetOfMask fullEdges = Finset.univ := by
  ext e
  simp [mem_edgeSetOfMask, fullEdges_testBit_of_lt e e.isLt]

/-- The executable scan never goes past 23. -/
theorem ctz23_le_23 (x : Nat) : ctz23 x ≤ 23 := by
  have hs := ctzStep_spec 23 x 0
  rcases hs with ⟨hend,_⟩ | ⟨hlt,_,_⟩
  · change ctzStep 23 x 0 ≤ 23
    omega
  · change ctzStep 23 x 0 ≤ 23
    omega

/-- For a coverage mask bounded by the 23 edge bits, equality with `fullEdges` is exactly
semantic full coverage. -/
theorem cov_eq_fullEdges_iff_reflect_covered_univ (st : BitState)
    (hbound : st.cov ≤ fullEdges) :
    st.cov = fullEdges ↔ (reflectBitState st).covered = Finset.univ := by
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
        have hu : e ∈ (reflectBitState st).covered := by
          rw [hcover]
          exact Finset.mem_univ e
        simpa [reflectBitState] using hu
      have hcovbit : st.cov.testBit i = true := (mem_edgeSetOfMask _ _).mp hmem
      rw [hcovbit, fullEdges_testBit_of_lt i hi]
    · have hi23 : 23 ≤ i := Nat.le_of_not_lt hi
      have hfull23 : fullEdges < 2^23 := by decide
      have hpow : 2^23 ≤ 2^i := Nat.pow_le_pow_right (by decide) hi23
      have hcovlt : st.cov < 2^i := lt_of_lt_of_le (lt_of_le_of_lt hbound hfull23) hpow
      have hfulllt : fullEdges < 2^i := lt_of_lt_of_le hfull23 hpow
      rw [Nat.testBit_eq_false_of_lt hcovlt, Nat.testBit_eq_false_of_lt hfulllt]

/-- If a bounded coverage mask is not full, the executable missing-edge scan finds an edge. -/
theorem ctz23_missing_lt_of_cov_ne_full (st : BitState)
    (hbound : st.cov ≤ fullEdges) (hne : st.cov ≠ fullEdges) :
    ctz23 (fullEdges ^^^ st.cov) < 23 := by
  by_contra hnotlt
  have hle := ctz23_le_23 (fullEdges ^^^ st.cov)
  have hge : 23 ≤ ctz23 (fullEdges ^^^ st.cov) := Nat.le_of_not_lt hnotlt
  have h23 : ctz23 (fullEdges ^^^ st.cov) = 23 := le_antisymm hle hge
  have hnolow := ctz23_eq_twenty_three_no_low_bits _ h23
  have hcover : (reflectBitState st).covered = Finset.univ := by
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
theorem step_order8Problem_reflect (target : Nat) (st : BitState) (c : Fin 79) :
    step (order8Problem target) (reflectBitState st) c =
      reflectBitState
        { cov := st.cov ||| candEdges.getD c.val 0
          inc := st.inc + candIncAdd.getD c.val 0
          sh := st.sh + candShapeAdd.getD c.val 0 } := by
  cases st
  simp [step, reflectBitState, order8Problem, edgeSetOfMask_lor]

#print axioms step_order8Problem_reflect

/-- Executable options at a bitmask state, exactly as computed by the scan. -/
def execOptions (target : Nat) (st : BitState) : List Nat :=
  let pair := ctz23 (fullEdges ^^^ st.cov)
  (TreeScan.calcOptions st.cov pair).filter fun ci =>
    TreeScan.validOption target st.inc st.sh ci

/-- Semantic branching options are exactly the executable filtered options, reflected across
`Fin 79` candidate indices.  This is the central finite-table reflection lemma. -/
theorem mem_semanticOptions_iff_mem_execOptions
    (target : Nat) (st : BitState) (c : Fin 79)
    (hlt : ctz23 (fullEdges ^^^ st.cov) < 23) :
    c ∈ options (order8Problem target) (order8Viable target)
        chooseLeastUncovered (reflectBitState st) ↔
      c.val ∈ execOptions target st := by
  let pair := ctz23 (fullEdges ^^^ st.cov)
  let e0 : Fin 23 := ⟨pair, by simpa [pair] using hlt⟩
  have hchoose : chooseLeastUncovered (reflectBitState st) = some e0 :=
    chooseLeastUncovered_reflect_eq_ctz st hlt
  rw [mem_options_iff]
  constructor
  · intro hopt
    rcases hopt with ⟨⟨e,hechoose,heedge⟩,hdisj,hviable⟩
    have heeq : e = e0 := by
      rw [hchoose] at hechoose
      exact (Option.some.inj hechoose).symm
    subst e
    rw [execOptions, List.mem_filter]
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
    rw [execOptions, List.mem_filter] at hm
    rcases hm with ⟨hraw,hviable⟩
    unfold TreeScan.calcOptions at hraw
    rw [List.mem_filter] at hraw
    rcases hraw with ⟨hlist,hlandbool⟩
    have heedge : e0 ∈ edgeSetOfMask (candEdges.getD c.val 0) := by
      have hbit := (mem_edgeCandList_iff_edge_bit e0 c).mp hlist
      exact (mem_edgeSetOfMask _ _).mpr hbit
    have hdisj : Disjoint (edgeSetOfMask (candEdges.getD c.val 0)) (reflectBitState st).covered := by
      have hland : candEdges.getD c.val 0 &&& st.cov = 0 := beq_iff_eq.mp hlandbool
      exact (disjoint_edgeSetOfMask_iff_land_eq_zero_of_le (candEdge_le_fullEdges c)).mpr hland
    exact ⟨⟨e0,hchoose,heedge⟩,hdisj,hviable⟩

#print axioms mem_semanticOptions_iff_mem_execOptions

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

theorem lt79_of_mem_execOptions (target : Nat) (st : BitState) (ci : Nat)
    (hlt : ctz23 (fullEdges ^^^ st.cov) < 23)
    (hm : ci ∈ execOptions target st) : ci < 79 := by
  let pair := ctz23 (fullEdges ^^^ st.cov)
  let e0 : Fin 23 := ⟨pair, by simpa [pair] using hlt⟩
  rw [execOptions, List.mem_filter] at hm
  unfold TreeScan.calcOptions at hm
  rw [List.mem_filter] at hm
  exact lt79_of_mem_edgeCandList e0 ci hm.1.1

/-- An executable option index reflects to a semantic option in `Fin 79`. -/
theorem mem_semanticOptions_of_mem_execOptions
    (target : Nat) (st : BitState) (ci : Nat)
    (hlt : ctz23 (fullEdges ^^^ st.cov) < 23)
    (hm : ci ∈ execOptions target st) :
    fin79OfNat ci ∈ options (order8Problem target) (order8Viable target)
      chooseLeastUncovered (reflectBitState st) := by
  have hci : ci < 79 := lt79_of_mem_execOptions target st ci hlt hm
  have hval : (fin79OfNat ci).val = ci := fin79OfNat_val_of_lt ci hci
  have hm' : (fin79OfNat ci).val ∈ execOptions target st := by
    rwa [hval]
  exact (mem_semanticOptions_iff_mem_execOptions target st (fin79OfNat ci) hlt).mpr hm'

/-- If the executable option list is empty, the semantic option finset is empty. -/
theorem semanticOptions_empty_of_execOptions_nil
    (target : Nat) (st : BitState)
    (hlt : ctz23 (fullEdges ^^^ st.cov) < 23)
    (hempty : execOptions target st = []) :
    options (order8Problem target) (order8Viable target)
      chooseLeastUncovered (reflectBitState st) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  have hm := (mem_semanticOptions_iff_mem_execOptions target st c hlt).mp hc
  rw [hempty] at hm
  simp at hm

#print axioms mem_semanticOptions_of_mem_execOptions
#print axioms semanticOptions_empty_of_execOptions_nil

/-- Remaining arithmetic obligation for the lowclique branch: any candidate participating in
a semantic completion must pass this monotone filter.  In the final integration this will be
proved from the exact shape target plus the lowclique incidence cost/support constraints. -/
def order8ViableSoundObligation (target : Nat) : Prop :=
  ViableSound (order8Problem target) (order8Viable target)

/-- Convert an executable search tree to the semantic tree type, using bounded recursion just
as in the executable validator. -/
def treeOfONode : Nat → TreeScan.ONode → ExactCoverTreeReflection.Tree (Fin 79)
  | 0, _ => .mk []
  | fuel+1, node =>
      .mk (node.children.map fun ch => (fin79OfNat ch.1, treeOfONode fuel ch.2))

#print axioms treeOfONode


/-- Full-cover unfolding of the executable validator, with no boolean simplification. -/
theorem validNode_succ_full (fuel target cov inc sh status pair : Nat)
    (children : List (Nat × TreeScan.ONode))
    (hcov : (cov == fullEdges) = true) :
    TreeScan.validNode (fuel+1) target (TreeScan.ONode.mk status pair children) cov inc sh =
      (sh != target && status == 0 && pair == 255 && children.isEmpty) := by
  rw [TreeScan.validNode.eq_2]
  rw [hcov]
  rfl

/-- Non-full unfolding of the executable validator, with no boolean simplification. -/
theorem validNode_succ_nonfull (fuel target cov inc sh status pair : Nat)
    (children : List (Nat × TreeScan.ONode))
    (hcov : (cov == fullEdges) = false) :
    TreeScan.validNode (fuel+1) target (TreeScan.ONode.mk status pair children) cov inc sh =
      (pair == ctz23 (fullEdges ^^^ cov) &&
        if ((TreeScan.calcOptions cov (ctz23 (fullEdges ^^^ cov))).filter fun ci =>
              TreeScan.validOption target inc sh ci).isEmpty then
          (status == 0 && children.isEmpty)
        else
          (status == 2 && TreeScan.childKeys children ==
              ((TreeScan.calcOptions cov (ctz23 (fullEdges ^^^ cov))).filter fun ci =>
                TreeScan.validOption target inc sh ci) &&
            children.all fun ch =>
              TreeScan.validNode fuel target ch.2
                (cov ||| candEdges.getD ch.1 0)
                (inc + candIncAdd.getD ch.1 0)
                (sh + candShapeAdd.getD ch.1 0))) := by
  rw [TreeScan.validNode.eq_2]
  rw [hcov]
  rfl

/-- Main recursive reflection theorem: executable node validation implies semantic tree validation
at the reflected bitmask state. -/
theorem validNode_reflects_validTree :
    ∀ fuel target (st : BitState) (node : TreeScan.ONode),
      st.cov ≤ fullEdges →
      TreeScan.validNode fuel target node st.cov st.inc st.sh = true →
      validTree (order8Problem target) (order8Viable target) chooseLeastUncovered
        fuel (reflectBitState st) (treeOfONode fuel node) = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro target st node hbound hv
      rw [TreeScan.validNode.eq_1] at hv
      simp at hv
  | succ fuel ih =>
      intro target st node hbound hv
      cases node with
      | mk status pair chs =>
          have htreenode :
              treeOfONode (fuel+1) (TreeScan.ONode.mk status pair chs) =
                Tree.mk (List.map (fun ch => (fin79OfNat ch.1, treeOfONode fuel ch.2)) chs) := rfl
          by_cases hcovfull : st.cov = fullEdges
          · have hcovbeq : (st.cov == fullEdges) = true := beq_iff_eq.mpr hcovfull
            rw [validNode_succ_full fuel target st.cov st.inc st.sh status pair chs hcovbeq] at hv
            simp at hv
            have hshneq : st.sh ≠ target := hv.1.1.1
            have hchildempty : chs = [] := hv.2
            rw [htreenode]
            rw [ExactCoverTreeReflection.validTree.eq_2]
            have hcoveruniv : (reflectBitState st).covered = Finset.univ :=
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
            rw [validNode_succ_nonfull fuel target st.cov st.inc st.sh status pair chs hcovbeq] at hv
            have hbranch := (Bool.and_eq_true_iff.mp hv).2
            have hctz : ctz23 (fullEdges ^^^ st.cov) < 23 :=
              ctz23_missing_lt_of_cov_ne_full st hbound hcovfull
            rw [htreenode]
            rw [ExactCoverTreeReflection.validTree.eq_2]
            have hnotcover : ¬ (reflectBitState st).covered = Finset.univ := by
              intro hc
              exact hcovfull ((cov_eq_fullEdges_iff_reflect_covered_univ st hbound).mpr hc)
            rw [if_neg hnotcover]
            have hoptseq :
                ((TreeScan.calcOptions st.cov (ctz23 (fullEdges ^^^ st.cov))).filter fun ci =>
                  TreeScan.validOption target st.inc st.sh ci) = execOptions target st := rfl
            rw [hoptseq] at hbranch
            cases hexec : execOptions target st with
            | nil =>
                rw [hexec] at hbranch
                simp at hbranch
                have hsempty := semanticOptions_empty_of_execOptions_nil target st hctz hexec
                have hcard0 : (options (order8Problem target) (order8Viable target)
                    chooseLeastUncovered (reflectBitState st)).card = 0 := by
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
                have hoptmem : opt ∈ execOptions target st := by
                  rw [hexec]
                  simp
                have hoptsem := mem_semanticOptions_of_mem_execOptions target st opt hctz hoptmem
                have hcardpos : 0 < (options (order8Problem target) (order8Viable target)
                    chooseLeastUncovered (reflectBitState st)).card :=
                  Finset.card_pos.mpr ⟨fin79OfNat opt,hoptsem⟩
                have hcardne : ¬ (options (order8Problem target) (order8Viable target)
                    chooseLeastUncovered (reflectBitState st)).card = 0 := by omega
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
                  have hkmemexec : och.1 ∈ execOptions target st := by
                    rw [hexec]
                    exact hkmem
                  have hklt : och.1 < 79 :=
                    lt79_of_mem_execOptions target st och.1 hctz hkmemexec
                  have hfinval : (fin79OfNat och.1).val = och.1 :=
                    fin79OfNat_val_of_lt och.1 hklt
                  have hchildbound :
                      (st.cov ||| candEdges.getD och.1 0) ≤ fullEdges :=
                    lor_le_fullEdges_of_le hbound (candEdge_le_fullEdges ⟨och.1,hklt⟩)
                  have hstep := step_order8Problem_reflect target st (fin79OfNat och.1)
                  rw [hfinval] at hstep
                  rw [hstep]
                  exact ih target
                    { cov := st.cov ||| candEdges.getD och.1 0
                      inc := st.inc + candIncAdd.getD och.1 0
                      sh := st.sh + candShapeAdd.getD och.1 0 }
                    och.2 hchildbound hvrec
                · apply List.all_eq_true.mpr
                  intro c hc
                  have hcopt : c ∈ options (order8Problem target) (order8Viable target)
                      chooseLeastUncovered (reflectBitState st) :=
                    Finset.mem_toList.mp hc
                  have hcexec : c.val ∈ execOptions target st :=
                    (mem_semanticOptions_iff_mem_execOptions target st c hctz).mp hcopt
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

#print axioms validNode_reflects_validTree

/-- Executable validation with the explicit coverage-bound invariant needed by reflection.
All states reachable from the initial exact-cover scan satisfy this invariant. -/
def order8ExecValid (target fuel : Nat) (st : BitState) (tree : TreeScan.ONode) : Bool :=
  decide (st.cov ≤ fullEdges) &&
    TreeScan.validNode fuel target tree st.cov st.inc st.sh

/-- The executable/semantic reflection instance for order-8 exact-cover trees. -/
def order8ExecutableReflection (target : Nat) :
    ExecutableReflection (order8Problem target) (order8Viable target)
      chooseLeastUncovered BitState TreeScan.ONode where
  reflectState := reflectBitState
  reflectTree := treeOfONode
  execValid := order8ExecValid target
  reflects := by
    intro fuel st tree hv
    unfold order8ExecValid at hv
    have hand := Bool.and_eq_true_iff.mp hv
    have hbound : st.cov ≤ fullEdges := of_decide_eq_true hand.1
    exact validNode_reflects_validTree fuel target st tree hbound hand.2


theorem edgeSetOfMask_zero : edgeSetOfMask 0 = ∅ := by
  ext e
  simp [edgeSetOfMask]

/-- Root bitmask state of every exceptional scan. -/
def initialBitState : BitState := ⟨0,0,0⟩

theorem reflect_initialBitState :
    reflectBitState initialBitState = ⟨∅,0,0⟩ := by
  unfold reflectBitState initialBitState
  rw [edgeSetOfMask_zero]

#print axioms order8ExecutableReflection
#print axioms reflect_initialBitState

/-- Kernel validation of the first exceptional tree at the reflected root state. -/
theorem tree0_exec_valid :
    order8ExecValid TreeScan.target0 32 initialBitState TreeScan.tree0 = true := by
  decide +kernel

/-- Certified reflection of the first exceptional tree, using the proved viability-soundness theorem. -/
def certifiedTree0 :
    CertifiedTree (order8Problem TreeScan.target0) (order8Viable TreeScan.target0)
      chooseLeastUncovered BitState TreeScan.ONode where
  fuel := 32
  tree := TreeScan.tree0
  exec := order8ExecutableReflection TreeScan.target0
  viable_sound := order8ViableSound TreeScan.target0
  choose_sound := chooseLeastUncovered_sound
  initial := initialBitState
  initial_reflect := reflect_initialBitState
  exec_valid := tree0_exec_valid

theorem no_completion_tree0 :
    ¬ ∃ T, Completion (order8Problem TreeScan.target0) ⟨∅,0,0⟩ T :=
  no_completion_of_certifiedTree _ _ _ certifiedTree0

#print axioms tree0_exec_valid
#print axioms certifiedTree0
#print axioms no_completion_tree0

/-- Kernel validation of exceptional tree 1 at the reflected root state. -/
theorem tree1_exec_valid :
    order8ExecValid TreeScan.target1 32 initialBitState TreeScan.tree1 = true := by
  decide +kernel

/-- Certified reflection of exceptional tree 1, using the proved viability-soundness theorem. -/
def certifiedTree1 :
    CertifiedTree (order8Problem TreeScan.target1) (order8Viable TreeScan.target1)
      chooseLeastUncovered BitState TreeScan.ONode where
  fuel := 32
  tree := TreeScan.tree1
  exec := order8ExecutableReflection TreeScan.target1
  viable_sound := order8ViableSound TreeScan.target1
  choose_sound := chooseLeastUncovered_sound
  initial := initialBitState
  initial_reflect := reflect_initialBitState
  exec_valid := tree1_exec_valid

theorem no_completion_tree1 :
    ¬ ∃ T, Completion (order8Problem TreeScan.target1) ⟨∅,0,0⟩ T :=
  no_completion_of_certifiedTree _ _ _ certifiedTree1

#print axioms tree1_exec_valid
#print axioms no_completion_tree1


/-- Kernel validation of exceptional tree 2 at the reflected root state. -/
theorem tree2_exec_valid :
    order8ExecValid TreeScan.target2 32 initialBitState TreeScan.tree2 = true := by
  decide +kernel

/-- Certified reflection of exceptional tree 2, using the proved viability-soundness theorem. -/
def certifiedTree2 :
    CertifiedTree (order8Problem TreeScan.target2) (order8Viable TreeScan.target2)
      chooseLeastUncovered BitState TreeScan.ONode where
  fuel := 32
  tree := TreeScan.tree2
  exec := order8ExecutableReflection TreeScan.target2
  viable_sound := order8ViableSound TreeScan.target2
  choose_sound := chooseLeastUncovered_sound
  initial := initialBitState
  initial_reflect := reflect_initialBitState
  exec_valid := tree2_exec_valid

theorem no_completion_tree2 :
    ¬ ∃ T, Completion (order8Problem TreeScan.target2) ⟨∅,0,0⟩ T :=
  no_completion_of_certifiedTree _ _ _ certifiedTree2

#print axioms tree2_exec_valid
#print axioms no_completion_tree2


/-- Kernel validation of exceptional tree 3 at the reflected root state. -/
theorem tree3_exec_valid :
    order8ExecValid TreeScan.target3 32 initialBitState TreeScan.tree3 = true := by
  decide +kernel

/-- Certified reflection of exceptional tree 3, using the proved viability-soundness theorem. -/
def certifiedTree3 :
    CertifiedTree (order8Problem TreeScan.target3) (order8Viable TreeScan.target3)
      chooseLeastUncovered BitState TreeScan.ONode where
  fuel := 32
  tree := TreeScan.tree3
  exec := order8ExecutableReflection TreeScan.target3
  viable_sound := order8ViableSound TreeScan.target3
  choose_sound := chooseLeastUncovered_sound
  initial := initialBitState
  initial_reflect := reflect_initialBitState
  exec_valid := tree3_exec_valid

theorem no_completion_tree3 :
    ¬ ∃ T, Completion (order8Problem TreeScan.target3) ⟨∅,0,0⟩ T :=
  no_completion_of_certifiedTree _ _ _ certifiedTree3

#print axioms tree3_exec_valid
#print axioms no_completion_tree3


/-- Kernel validation of exceptional tree 4 at the reflected root state. -/
theorem tree4_exec_valid :
    order8ExecValid TreeScan.target4 32 initialBitState TreeScan.tree4 = true := by
  decide +kernel

/-- Certified reflection of exceptional tree 4, using the proved viability-soundness theorem. -/
def certifiedTree4 :
    CertifiedTree (order8Problem TreeScan.target4) (order8Viable TreeScan.target4)
      chooseLeastUncovered BitState TreeScan.ONode where
  fuel := 32
  tree := TreeScan.tree4
  exec := order8ExecutableReflection TreeScan.target4
  viable_sound := order8ViableSound TreeScan.target4
  choose_sound := chooseLeastUncovered_sound
  initial := initialBitState
  initial_reflect := reflect_initialBitState
  exec_valid := tree4_exec_valid

theorem no_completion_tree4 :
    ¬ ∃ T, Completion (order8Problem TreeScan.target4) ⟨∅,0,0⟩ T :=
  no_completion_of_certifiedTree _ _ _ certifiedTree4

#print axioms tree4_exec_valid
#print axioms no_completion_tree4


/-- Kernel validation of exceptional tree 5 at the reflected root state. -/
theorem tree5_exec_valid :
    order8ExecValid TreeScan.target5 32 initialBitState TreeScan.tree5 = true := by
  decide +kernel

/-- Certified reflection of exceptional tree 5, using the proved viability-soundness theorem. -/
def certifiedTree5 :
    CertifiedTree (order8Problem TreeScan.target5) (order8Viable TreeScan.target5)
      chooseLeastUncovered BitState TreeScan.ONode where
  fuel := 32
  tree := TreeScan.tree5
  exec := order8ExecutableReflection TreeScan.target5
  viable_sound := order8ViableSound TreeScan.target5
  choose_sound := chooseLeastUncovered_sound
  initial := initialBitState
  initial_reflect := reflect_initialBitState
  exec_valid := tree5_exec_valid

theorem no_completion_tree5 :
    ¬ ∃ T, Completion (order8Problem TreeScan.target5) ⟨∅,0,0⟩ T :=
  no_completion_of_certifiedTree _ _ _ certifiedTree5

#print axioms tree5_exec_valid
#print axioms no_completion_tree5

/-- Remaining executable-reflection obligation for one exceptional target.  A complete instance
must show that the bitmask `validTree` recursion implies the semantic recursion at every
reflected partial state. -/
def order8ExecutableReflectionObligation (target : Nat) : Prop :=
  Nonempty (ExecutableReflection (order8Problem target) (order8Viable target)
    chooseLeastUncovered BitState TreeScan.ONode)

#print axioms reflectBitState
#print axioms order8Viable

#print axioms order8Problem

end Order8SemanticReflection
