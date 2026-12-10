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
  aux c := candIncAdd.getD c.val 0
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

/-- Remaining arithmetic obligation for the lowclique branch: any candidate participating in
a semantic completion must pass this monotone filter.  In the final integration this will be
proved from the exact shape target plus the lowclique incidence cost/support constraints. -/
def order8ViableSoundObligation (target : Nat) : Prop :=
  ViableSound (order8Problem target) (order8Viable target)

/-- Remaining executable-reflection obligation for one exceptional target.  A complete instance
must show that the bitmask `validTree` recursion implies the semantic recursion at every
reflected partial state. -/
def order8ExecutableReflectionObligation (target : Nat) : Prop :=
  Nonempty (ExecutableReflection (order8Problem target) (order8Viable target)
    chooseLeastUncovered BitState)

#print axioms reflectBitState
#print axioms order8Viable

#print axioms order8Problem

end Order8SemanticReflection
