import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases

/-!
# Minimal semantic reflection interface for exact-cover search trees

This file separates the mathematical meaning of an exact-cover recursion tree from the concrete
bitmask representation.  It is deliberately an interface artifact: the final theorem exposes the
exact soundness obligation that a bit-level validated tree must satisfy, without hiding that
obligation behind an axiom or a `sorry`.
-/

namespace ExactCoverTreeReflection

/-- Arithmetic extraction of a base-16 digit.  This is the semantic counterpart of the
bit-packed shape/incidence accumulators used by the executable certificate. -/
def anib (x i : Nat) : Nat := x / 16^i % 16

theorem decomp_digit (x i : Nat) :
    x = x % 16^i + 16^i * (anib x i + 16 * (x / 16^i / 16)) := by
  have h1 := Nat.mod_add_div x (16^i)
  have h2 := Nat.mod_add_div (x / 16^i) 16
  unfold anib
  have h2p := congrArg (fun z => 16^i * z) h2
  calc
    x = x % 16^i + 16^i * (x / 16^i) := (Nat.mod_add_div x (16^i)).symm
    _ = x % 16^i + 16^i * ((x / 16^i) % 16 + 16 * (x / 16^i / 16)) := by
      rw [← h2p]

theorem low_add_lt_pow (x y i : Nat)
    (h : ∀ j, j < i → anib x j + anib y j < 16) :
    x % 16^i + y % 16^i < 16^i := by
  induction i with
  | zero =>
      rw [pow_zero]
      have hx : x % 1 = 0 := Nat.mod_one x
      have hy : y % 1 = 0 := Nat.mod_one y
      omega
  | succ i ih =>
      have hi : anib x i + anib y i < 16 := h i (Nat.lt_succ_self i)
      have hlow : x % 16^i + y % 16^i < 16^i := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self i)))
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
      unfold anib at hi
      have hp : 0 < 16^i := by positivity
      have hp16 : 16^(i+1) = 16 * 16^i := by
        rw [pow_succ]
        ring
      rw [hp16]
      have hdigit :
          16^i * (x / 16^i % 16) + 16^i * (y / 16^i % 16) ≤ 15 * 16^i := by
        rw [← Nat.mul_add]
        have hmul := Nat.mul_le_mul_left (16^i) (Nat.le_pred_of_lt hi)
        have hpred : Nat.pred 16 = 15 := by decide
        rw [hpred, Nat.mul_comm (16^i) 15] at hmul
        exact hmul
      omega

theorem decomp_add_digitwise (x y i : Nat) :
    x + y = x % 16^i + y % 16^i +
      16^i * (anib x i + anib y i + 16 * (x / 16^i / 16 + y / 16^i / 16)) := by
  have hx := decomp_digit x i
  have hy := decomp_digit y i
  have hxy : x + y =
      (x % 16^i + 16^i * (anib x i + 16 * (x / 16^i / 16))) +
      (y % 16^i + 16^i * (anib y i + 16 * (y / 16^i / 16))) := by
    exact congrArg₂ Nat.add hx hy
  rw [hxy]
  ring

theorem testBit_mod_pow2 (x n i : Nat) :
    (x % 2^n).testBit i = (x.testBit i && decide (i < n)) := by
  induction i generalizing x n with
  | zero =>
      cases n with
      | zero =>
          rw [pow_zero, Nat.mod_one x]
          simp [Nat.testBit_zero]
      | succ n =>
          rw [Nat.testBit_zero, Nat.testBit_zero]
          have hdvd : 2 ∣ 2^(n+1) := by
            rw [pow_succ, Nat.mul_comm]
            exact dvd_mul_right 2 (2^n)
          rw [Nat.mod_mod_of_dvd x hdvd]
          simp
  | succ i ih =>
      cases n with
      | zero =>
          have hzero : x % 1 = 0 := Nat.mod_one x
          rw [pow_zero, hzero]
          simp
      | succ m =>
          rw [Nat.testBit_succ]
          have hdiv : (x % 2^(m+1)) / 2 = (x / 2) % 2^m := by
            rw [show 2^(m+1) = 2 * 2^m by rw [pow_succ, Nat.mul_comm]]
            exact Nat.mod_mul_right_div_self x 2 (2^m)
          rw [hdiv, ih (x/2) m]
          rw [← Nat.testBit_succ]
          have hlt : (i + 1 < m + 1) ↔ (i < m) := by omega
          have hdec : decide (i + 1 < m + 1) = decide (i < m) :=
            decide_eq_decide.mpr hlt
          rw [hdec]

theorem testBit15 (i : Nat) : (15).testBit i = decide (i < 4) := by
  by_cases hi : i < 4
  · interval_cases i <;> decide
  · have hi4 : 4 ≤ i := Nat.le_of_not_lt hi
    have h16le : 16 ≤ 2^i := by
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hi4
      simpa using hpow
    have hlt : 15 < 2^i := lt_of_lt_of_le (by decide) h16le
    rw [Nat.testBit_eq_false_of_lt hlt]
    simp [hi]

theorem land15_eq_mod16 (x : Nat) : x &&& 15 = x % 16 := by
  change x &&& 15 = x % 2^4
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_land, testBit15]
  rw [← testBit_mod_pow2 x 4 i]

theorem pow16_eq (i : Nat) : 2^(4*i) = 16^i := by
  rw [show 16 = 2^4 by decide]
  rw [← Nat.pow_mul]

/-- Bitwise packed-nibble extraction is exactly arithmetic base-16 digit extraction. -/
theorem bitwise_nib_eq_anib (x i : Nat) :
    (x >>> (4*i)) &&& 15 = anib x i := by
  unfold anib
  rw [Nat.shiftRight_eq_div_pow, land15_eq_mod16, pow16_eq]

#print axioms bitwise_nib_eq_anib

/-- Addition of packed base-16 accumulators is digitwise whenever no digit carries. -/
theorem anib_add_of_digitwise (x y i : Nat)
    (hlower : ∀ j, j < i → anib x j + anib y j < 16)
    (hdigit : anib x i + anib y i < 16) :
    anib (x + y) i = anib x i + anib y i := by
  have hlow : x % 16^i + y % 16^i < 16^i := low_add_lt_pow x y i hlower
  have hexp := decomp_add_digitwise x y i
  have hp : 0 < 16^i := by positivity
  have hdiv :
      (x + y) / 16^i =
        anib x i + anib y i + 16 * (x / 16^i / 16 + y / 16^i / 16) := by
    rw [hexp, Nat.add_mul_div_left _ _ hp]
    have hzero : (x % 16^i + y % 16^i) / 16^i = 0 := Nat.div_eq_of_lt hlow
    rw [hzero, Nat.zero_add]
  unfold anib
  rw [hdiv]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdigit]
  rfl

variable {E C : Type*} [DecidableEq E] [DecidableEq C] [Fintype E] [Fintype C]
variable {ExecState ExecTree : Type*}

/-- Exact-cover problem data. `shape` is a scalar exact accumulator; packed shape-count vectors
can instantiate it. -/
structure Problem (E C : Type*) [DecidableEq E] [DecidableEq C] [Fintype E] [Fintype C] where
  edgeSet : C → Finset E
  shape : C → Nat
  target : Nat
  /-- Componentwise shape-count vector represented by the packed scalar `shape`. -/
  shapeVec : C → Nat → Nat
  /-- Componentwise target shape-count vector. -/
  targetVec : Nat → Nat
  /-- Shape vector entries agree with base-16 digits of the packed row accumulator. -/
  shapeVec_eq_digit : ∀ c i, shapeVec c i = anib (shape c) i
  /-- Target vector entries agree with base-16 digits of the packed scalar target. -/
  targetVec_eq_digit : ∀ i, targetVec i = anib target i
  /-- Every target digit is below the base, so exact completion rules out digitwise overflow. -/
  targetVec_lt_base : ∀ i, targetVec i < 16
  /-- Additive auxiliary accumulator available to pruning predicates (for example packed incidence counts). -/
  aux : C → Nat
  /-- Componentwise auxiliary vector represented by the packed scalar `aux`. -/
  auxVec : C → Nat → Nat
  /-- Coordinatewise exact-cover bound for the auxiliary vector. -/
  auxBound : Nat → Nat
  /-- Auxiliary vector entries agree with base-16 digits of the packed row accumulator. -/
  auxVec_eq_digit : ∀ c i, auxVec c i = anib (aux c) i
  /-- Every auxiliary bound is below the base, preventing digitwise overflow. -/
  auxBound_lt_base : ∀ i, auxBound i < 16
  /-- Final validity constraint on the total additive auxiliary accumulator. -/
  auxValid : Nat → Prop
  edge_nonempty : ∀ c, (edgeSet c).Nonempty

/-- A partial exact-cover search state. -/
structure State (E : Type*) [DecidableEq E] [Fintype E] where
  covered : Finset E
  shapeAcc : Nat
  auxAcc : Nat

/-- Semantic completion of a partial state.  The remaining candidates are edge-disjoint from
the partial cover and from one another, finish the edge universe, and hit the exact target. -/
def Completion (P : Problem E C) (st : State E) (T : Finset C) : Prop :=
  (∀ c ∈ T, Disjoint (P.edgeSet c) st.covered) ∧
  (∀ c ∈ T, ∀ d ∈ T, c ≠ d → Disjoint (P.edgeSet c) (P.edgeSet d)) ∧
  st.covered ∪ T.biUnion P.edgeSet = Finset.univ ∧
  st.shapeAcc + (∑ c ∈ T, P.shape c) = P.target ∧
  P.auxValid (st.auxAcc + (∑ c ∈ T, P.aux c)) ∧
  (∀ i, anib st.shapeAcc i + (∑ c ∈ T, P.shapeVec c i) = P.targetVec i) ∧
  ∀ i, anib st.auxAcc i + (∑ c ∈ T, P.auxVec c i) ≤ P.auxBound i

/-- A chooser returns some currently uncovered edge, and returns `none` only for a full cover. -/
def ChooseOracle (choose : State E → Option E) : Prop :=
  (∀ st e, choose st = some e → e ∉ st.covered) ∧
  (∀ st, choose st = none → st.covered = Finset.univ)

/-- Semantic branching option: the candidate contains the chosen uncovered edge, is disjoint
from the current partial cover, and passes the arithmetic viability filter. -/
def IsOption (P : Problem E C) (viable : State E → C → Bool)
    (choose : State E → Option E) (st : State E) (c : C) : Prop :=
  (∃ e, choose st = some e ∧ e ∈ P.edgeSet c) ∧
  Disjoint (P.edgeSet c) st.covered ∧
  viable st c = true

/-- The state after selecting a candidate. -/
def step (P : Problem E C) (st : State E) (c : C) : State E :=
  { covered := st.covered ∪ P.edgeSet c
    shapeAcc := st.shapeAcc + P.shape c
    auxAcc := st.auxAcc + P.aux c }

/-- A finite branching tree; empty child lists are leaves. -/
inductive Tree (C : Type*) where
  | mk (children : List (C × Tree C))

/-- The semantic option set at a state.  This interface is intentionally noncomputable: the
bit-level certificate supplies the executable finite representation separately. -/
noncomputable def options (P : Problem E C) (viable : State E → C → Bool)
    (choose : State E → Option E) (st : State E) : Finset C := by
  classical
  exact Finset.univ.filter fun c => IsOption P viable choose st c

/-- Validate a recursion tree against the semantic branching rule.  A full-cover leaf is
rejected exactly when the scalar shape accumulator misses target.  Child order and uniqueness
are deliberately irrelevant for semantic soundness. -/
noncomputable def validTree (P : Problem E C) (viable : State E → C → Bool)
    (choose : State E → Option E) : Nat → State E → Tree C → Bool
  | 0, _, _ => false
  | fuel+1, st, .mk children =>
      if st.covered = Finset.univ then
        children.isEmpty && decide (st.shapeAcc ≠ P.target)
      else
        let opts := options P viable choose st
        if opts.card = 0 then
          children.isEmpty
        else
          children.all (fun ch => validTree P viable choose fuel (step P st ch.1) ch.2) &&
          opts.toList.all (fun c => children.any (fun ch => ch.1 = c))

/-- Correctness obligation for an arithmetic viability filter: every candidate in a semantic
completion must pass the filter at the current state.  Concrete certificates must prove this
from exact target/shape arithmetic and monotonic pruning. -/
def ViableSound (P : Problem E C) (viable : State E → C → Bool) : Prop :=
  ∀ st T c, Completion P st T → c ∈ T → viable st c = true


lemma mem_options_iff (P : Problem E C) (viable : State E → C → Bool)
    (choose : State E → Option E) (st : State E) (c : C) :
    c ∈ options P viable choose st ↔ IsOption P viable choose st c := by
  classical
  simp [options]

/-- Every semantic completion has a candidate covering the oracle-selected uncovered edge,
and that candidate is one of the branching options. -/
theorem completion_candidate_option
    (P : Problem E C) (viable : State E → C → Bool) (choose : State E → Option E)
    (hviable : ViableSound P viable)
    (hchoose : ChooseOracle choose)
    (st : State E) (T : Finset C) (hcomp : Completion P st T)
    (e : E) (hechoose : choose st = some e) :
    ∃ c ∈ T, c ∈ options P viable choose st := by
  have henot : e ∉ st.covered := hchoose.1 st e hechoose
  have heunion : e ∈ st.covered ∪ T.biUnion P.edgeSet := by
    rw [hcomp.2.2.1]
    exact Finset.mem_univ e
  have heT : e ∈ T.biUnion P.edgeSet := by
    rcases Finset.mem_union.mp heunion with hcov | hT
    · exact False.elim (henot hcov)
    · exact hT
  obtain ⟨c,hcT,hec⟩ := Finset.mem_biUnion.mp heT
  refine ⟨c,hcT,?_⟩
  rw [mem_options_iff]
  exact ⟨⟨e,hechoose,hec⟩, hcomp.1 c hcT, hviable st T c hcomp hcT⟩

/-- Removing the branching candidate from a completion yields a completion of the stepped
state.  This is the key recursion invariant of exact-cover tree soundness. -/
theorem completion_erase_step
    (P : Problem E C) (st : State E) (T : Finset C) (c : C)
    (hcomp : Completion P st T) (hcT : c ∈ T) :
    Completion P (step P st c) (T.erase c) := by
  rcases hcomp with ⟨hdisjCovered,hpair,hunion,hshape,hauxValid,hvec,hauxvec⟩
  have hsplit_sum : P.shape c + (∑ x ∈ T.erase c, P.shape x) = ∑ x ∈ T, P.shape x :=
    Finset.add_sum_erase T (fun x => P.shape x) hcT
  have hsplit_aux : P.aux c + (∑ x ∈ T.erase c, P.aux x) = ∑ x ∈ T, P.aux x :=
    Finset.add_sum_erase T (fun x => P.aux x) hcT
  have hsplit_union : P.edgeSet c ∪ (T.erase c).biUnion P.edgeSet = T.biUnion P.edgeSet := by
    conv_rhs => rw [← Finset.insert_erase hcT]
    rw [Finset.biUnion_insert]
  constructor
  · intro d hd
    have hdT : d ∈ T := (Finset.mem_erase.mp hd).2
    have hdne : d ≠ c := (Finset.mem_erase.mp hd).1
    have hdc : Disjoint (P.edgeSet d) st.covered := hdisjCovered d hdT
    have hdc2 : Disjoint (P.edgeSet d) (P.edgeSet c) := hpair d hdT c hcT hdne
    rw [step]
    exact Finset.disjoint_union_right.mpr ⟨hdc,hdc2⟩
  constructor
  · intro a ha b hb hne
    exact hpair a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 hne
  constructor
  · rw [step, Finset.union_assoc, hsplit_union]
    exact hunion
  constructor
  · rw [step]
    change (st.shapeAcc + P.shape c) + (∑ x ∈ T.erase c, P.shape x) = P.target
    rw [← hsplit_sum] at hshape
    omega
  constructor
  · rw [step]
    change P.auxValid ((st.auxAcc + P.aux c) + (∑ x ∈ T.erase c, P.aux x))
    rw [Nat.add_assoc, hsplit_aux]
    exact hauxValid
  constructor
  · intro i
    rw [step]
    change anib (st.shapeAcc + P.shape c) i + (∑ x ∈ T.erase c, P.shapeVec x i) = P.targetVec i
    have hdigit_bound (j : Nat) : anib st.shapeAcc j + anib (P.shape c) j < 16 := by
      have hvj := hvec j
      have hsplit_vec : P.shapeVec c j + (∑ x ∈ T.erase c, P.shapeVec x j) =
          ∑ x ∈ T, P.shapeVec x j :=
        Finset.add_sum_erase T (fun x => P.shapeVec x j) hcT
      have hle : anib st.shapeAcc j + P.shapeVec c j ≤ P.targetVec j := by
        omega
      have hlt : anib st.shapeAcc j + P.shapeVec c j < 16 :=
        lt_of_le_of_lt hle (P.targetVec_lt_base j)
      simpa [P.shapeVec_eq_digit c j] using hlt
    have hadd : anib (st.shapeAcc + P.shape c) i =
        anib st.shapeAcc i + anib (P.shape c) i :=
      anib_add_of_digitwise st.shapeAcc (P.shape c) i
        (fun j _ => hdigit_bound j) (hdigit_bound i)
    rw [hadd, ← P.shapeVec_eq_digit c i]
    have hv := hvec i
    have hsplit_vec_i : P.shapeVec c i + (∑ x ∈ T.erase c, P.shapeVec x i) =
        ∑ x ∈ T, P.shapeVec x i :=
      Finset.add_sum_erase T (fun x => P.shapeVec x i) hcT
    omega
  · intro i
    rw [step]
    change anib (st.auxAcc + P.aux c) i + (∑ x ∈ T.erase c, P.auxVec x i) ≤ P.auxBound i
    have hdigit_bound (j : Nat) : anib st.auxAcc j + anib (P.aux c) j < 16 := by
      have hvj := hauxvec j
      have hsplit_vec : P.auxVec c j + (∑ x ∈ T.erase c, P.auxVec x j) =
          ∑ x ∈ T, P.auxVec x j :=
        Finset.add_sum_erase T (fun x => P.auxVec x j) hcT
      have hle : anib st.auxAcc j + P.auxVec c j ≤ P.auxBound j := by
        omega
      have hlt : anib st.auxAcc j + P.auxVec c j < 16 :=
        lt_of_le_of_lt hle (P.auxBound_lt_base j)
      simpa [P.auxVec_eq_digit c j] using hlt
    have hadd : anib (st.auxAcc + P.aux c) i =
        anib st.auxAcc i + anib (P.aux c) i :=
      anib_add_of_digitwise st.auxAcc (P.aux c) i
        (fun j _ => hdigit_bound j) (hdigit_bound i)
    rw [hadd, ← P.auxVec_eq_digit c i]
    have hv := hauxvec i
    have hsplit_vec_i : P.auxVec c i + (∑ x ∈ T.erase c, P.auxVec x i) =
        ∑ x ∈ T, P.auxVec x i :=
      Finset.add_sum_erase T (fun x => P.auxVec x i) hcT
    omega

/-- Digitwise expansion of a finite sum of packed base-16 row accumulators.  The uniform
coordinatewise bound below the base rules out every carry, so packed addition is exactly vector
addition. -/
theorem anib_finset_sum_of_digitwise_bounded
    (packed : C → Nat) (vec : C → Nat → Nat)
    (hvec : ∀ c i, vec c i = anib (packed c) i)
    (bound : Nat → Nat) (hbbase : ∀ i, bound i < 16)
    (x : Nat) (T : Finset C) :
    (∀ i, anib x i + (∑ c ∈ T, vec c i) ≤ bound i) →
    ∀ i, anib (x + ∑ c ∈ T, packed c) i = anib x i + (∑ c ∈ T, vec c i) := by
  induction T using Finset.induction_on with
  | empty =>
      intro hbound i
      simp
  | insert a s has ih =>
      intro hbound i
      have hbound_s : ∀ j, anib x j + (∑ c ∈ s, vec c j) ≤ bound j := by
        intro j
        have hj := hbound j
        rw [Finset.sum_insert has] at hj
        omega
      have ih_digits := ih hbound_s
      have hpacksplit : x + (∑ c ∈ insert a s, packed c) =
          (x + ∑ c ∈ s, packed c) + packed a := by
        rw [Finset.sum_insert has]
        omega
      rw [hpacksplit]
      have hdigit_bound (j : Nat) :
          anib (x + ∑ c ∈ s, packed c) j + anib (packed a) j < 16 := by
        have hacc := ih_digits j
        have htotal := hbound j
        rw [Finset.sum_insert has] at htotal
        have hrow := hvec a j
        have hle : anib x j + (∑ c ∈ s, vec c j) + vec a j ≤ bound j := by
          omega
        have hlt : anib x j + (∑ c ∈ s, vec c j) + vec a j < 16 :=
          lt_of_le_of_lt hle (hbbase j)
        omega
      have hadd : anib ((x + ∑ c ∈ s, packed c) + packed a) i =
          anib (x + ∑ c ∈ s, packed c) i + anib (packed a) i :=
        anib_add_of_digitwise (x + ∑ c ∈ s, packed c) (packed a) i
          (fun j _ => hdigit_bound j) (hdigit_bound i)
      rw [hadd, ih_digits i, ← hvec a i, Finset.sum_insert has]
      omega

#print axioms anib_finset_sum_of_digitwise_bounded

/-- The packed shape digit after adding a completion member is digitwise and target-bounded. -/
theorem step_shape_digit_le_target_of_completion
    (P : Problem E C) (st : State E) (T : Finset C) (c : C)
    (hcomp : Completion P st T) (hcT : c ∈ T) (i : Nat) :
    anib (st.shapeAcc + P.shape c) i ≤ P.targetVec i := by
  rcases hcomp with ⟨_,_,_,_,_,hvec,_⟩
  have hdigit_bound (j : Nat) : anib st.shapeAcc j + anib (P.shape c) j < 16 := by
    have hvj := hvec j
    have hsplit_vec : P.shapeVec c j + (∑ x ∈ T.erase c, P.shapeVec x j) =
        ∑ x ∈ T, P.shapeVec x j :=
      Finset.add_sum_erase T (fun x => P.shapeVec x j) hcT
    have hle : anib st.shapeAcc j + P.shapeVec c j ≤ P.targetVec j := by
      omega
    have hlt : anib st.shapeAcc j + P.shapeVec c j < 16 :=
      lt_of_le_of_lt hle (P.targetVec_lt_base j)
    simpa [P.shapeVec_eq_digit c j] using hlt
  have hadd : anib (st.shapeAcc + P.shape c) i =
      anib st.shapeAcc i + anib (P.shape c) i :=
    anib_add_of_digitwise st.shapeAcc (P.shape c) i
      (fun j _ => hdigit_bound j) (hdigit_bound i)
  rw [hadd, ← P.shapeVec_eq_digit c i]
  have hv := hvec i
  have hsplit_vec_i : P.shapeVec c i + (∑ x ∈ T.erase c, P.shapeVec x i) =
      ∑ x ∈ T, P.shapeVec x i :=
    Finset.add_sum_erase T (fun x => P.shapeVec x i) hcT
  omega

/-- The packed auxiliary digit after adding a completion member expands digitwise. -/
theorem step_aux_digit_eq_of_completion
    (P : Problem E C) (st : State E) (T : Finset C) (c : C)
    (hcomp : Completion P st T) (hcT : c ∈ T) (i : Nat) :
    anib (st.auxAcc + P.aux c) i = anib st.auxAcc i + P.auxVec c i := by
  rcases hcomp with ⟨_,_,_,_,_,_,hauxvec⟩
  have hdigit_bound (j : Nat) : anib st.auxAcc j + anib (P.aux c) j < 16 := by
    have hvj := hauxvec j
    have hsplit_vec : P.auxVec c j + (∑ x ∈ T.erase c, P.auxVec x j) =
        ∑ x ∈ T, P.auxVec x j :=
      Finset.add_sum_erase T (fun x => P.auxVec x j) hcT
    have hle : anib st.auxAcc j + P.auxVec c j ≤ P.auxBound j := by
      omega
    have hlt : anib st.auxAcc j + P.auxVec c j < 16 :=
      lt_of_le_of_lt hle (P.auxBound_lt_base j)
    simpa [P.auxVec_eq_digit c j] using hlt
  have hadd : anib (st.auxAcc + P.aux c) i =
      anib st.auxAcc i + anib (P.aux c) i :=
    anib_add_of_digitwise st.auxAcc (P.aux c) i
      (fun j _ => hdigit_bound j) (hdigit_bound i)
  rw [hadd, ← P.auxVec_eq_digit c i]

#print axioms step_aux_digit_eq_of_completion

/-- The packed auxiliary digit after adding a completion member is digitwise and bounded. -/
theorem step_aux_digit_le_bound_of_completion
    (P : Problem E C) (st : State E) (T : Finset C) (c : C)
    (hcomp : Completion P st T) (hcT : c ∈ T) (i : Nat) :
    anib (st.auxAcc + P.aux c) i ≤ P.auxBound i := by
  rcases hcomp with ⟨_,_,_,_,_,_,hauxvec⟩
  have hdigit_bound (j : Nat) : anib st.auxAcc j + anib (P.aux c) j < 16 := by
    have hvj := hauxvec j
    have hsplit_vec : P.auxVec c j + (∑ x ∈ T.erase c, P.auxVec x j) =
        ∑ x ∈ T, P.auxVec x j :=
      Finset.add_sum_erase T (fun x => P.auxVec x j) hcT
    have hle : anib st.auxAcc j + P.auxVec c j ≤ P.auxBound j := by
      omega
    have hlt : anib st.auxAcc j + P.auxVec c j < 16 :=
      lt_of_le_of_lt hle (P.auxBound_lt_base j)
    simpa [P.auxVec_eq_digit c j] using hlt
  have hadd : anib (st.auxAcc + P.aux c) i =
      anib st.auxAcc i + anib (P.aux c) i :=
    anib_add_of_digitwise st.auxAcc (P.aux c) i
      (fun j _ => hdigit_bound j) (hdigit_bound i)
  rw [hadd, ← P.auxVec_eq_digit c i]
  have hv := hauxvec i
  have hsplit_vec_i : P.auxVec c i + (∑ x ∈ T.erase c, P.auxVec x i) =
      ∑ x ∈ T, P.auxVec x i :=
    Finset.add_sum_erase T (fun x => P.auxVec x i) hcT
  omega

#print axioms step_shape_digit_le_target_of_completion
#print axioms step_aux_digit_le_bound_of_completion

#print axioms completion_candidate_option
#print axioms completion_erase_step

/-- The desired semantic reflection theorem for a validated recursion tree. -/
def TreeSoundnessStatement (P : Problem E C) (viable : State E → C → Bool)
    (choose : State E → Option E) : Prop :=
  ∀ fuel st tree,
    validTree P viable choose fuel st tree = true →
    ¬ ∃ T, Completion P st T

/-- Generic soundness of semantic exact-cover recursion trees.  The proof uses only the
completion/option recursion invariant; concrete arithmetic filters enter through
`ViableSound`. -/
theorem treeSoundness
    (P : Problem E C) (viable : State E → C → Bool) (choose : State E → Option E)
    (hviable : ViableSound P viable)
    (hchoose : ChooseOracle choose) :
    TreeSoundnessStatement P viable choose := by
  intro fuel
  induction fuel with
  | zero =>
      intro st tree hv
      simp [validTree] at hv
  | succ fuel ih =>
      intro st tree hv
      cases tree with
      | mk children =>
          intro hcomp
          unfold validTree at hv
          by_cases hfull : st.covered = Finset.univ
          · rw [if_pos hfull] at hv
            rcases hcomp with ⟨T,hT⟩
            have hemptyT : T = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro c hcT
              obtain ⟨e,he⟩ := P.edge_nonempty c
              have hdisj := hT.1 c hcT
              have hecov : e ∈ st.covered := by
                rw [hfull]
                exact Finset.mem_univ e
              exact (Finset.disjoint_left.mp hdisj) he hecov
            have hshape := hT.2.2.2.1
            rw [hemptyT] at hshape
            simp at hshape
            have hand := (Bool.and_eq_true _ _).mp hv
            have hne : st.shapeAcc ≠ P.target := of_decide_eq_true hand.2
            exact hne hshape
          · rw [if_neg hfull] at hv
            rcases hcomp with ⟨T,hT⟩
            cases hch : choose st with
            | none =>
                exact hfull (hchoose.2 st hch)
            | some e =>
                obtain ⟨c,hcT,hcopt⟩ := completion_candidate_option P viable choose
                  hviable hchoose st T hT e hch
                have hcardpos : 0 < (options P viable choose st).card :=
                  Finset.card_pos.mpr ⟨c,hcopt⟩
                have hnotzero : ¬ (options P viable choose st).card = 0 := by omega
                rw [if_neg hnotzero] at hv
                have hand := (Bool.and_eq_true _ _).mp hv
                have hclist : c ∈ (options P viable choose st).toList :=
                  Finset.mem_toList.mpr hcopt
                have hcbranchbool :=
                  (List.all_eq_true.mp hand.2) c hclist
                obtain ⟨ch,hchmem,hkeybool⟩ := List.any_eq_true.mp hcbranchbool
                have hkey : ch.1 = c := of_decide_eq_true hkeybool
                have hchildvalid :=
                  (List.all_eq_true.mp hand.1) ch hchmem
                have hstepcomp : Completion P (step P st c) (T.erase c) :=
                  completion_erase_step P st T c hT hcT
                rw [← hkey] at hstepcomp
                exact (ih (step P st ch.1) ch.2 hchildvalid) ⟨T.erase ch.1,hstepcomp⟩

#print axioms treeSoundness

/-- Reflection obligation connecting an external executable validator (for example the order-8
bitmask validator) to the semantic tree validator.  Reflection is state-indexed, because the
proof must recurse through partially covered states rather than only inspect the root. -/
structure ExecutableReflection (P : Problem E C) (viable : State E → C → Bool)
    (choose : State E → Option E) (ExecState ExecTree : Type*) where
  reflectState : ExecState → State E
  reflectTree : Nat → ExecTree → Tree C
  execValid : Nat → ExecState → ExecTree → Bool
  reflects : ∀ fuel st tree, execValid fuel st tree = true →
    validTree P viable choose fuel (reflectState st) (reflectTree fuel tree) = true

/-- A certified tree packages executable validation, semantic reflection, and the two
semantic hypotheses needed for generic tree soundness.  The order-8 certificate is complete
once each exceptional vector supplies this structure. -/
structure CertifiedTree (P : Problem E C) (viable : State E → C → Bool)
    (choose : State E → Option E) (ExecState ExecTree : Type*) where
  fuel : Nat
  tree : ExecTree
  exec : ExecutableReflection P viable choose ExecState ExecTree
  viable_sound : ViableSound P viable
  choose_sound : ChooseOracle choose
  initial : ExecState
  initial_reflect : exec.reflectState initial = ⟨∅,0,0⟩
  exec_valid : exec.execValid fuel initial tree = true

/-- Immediate semantic exclusion exposed by any certified exact-cover tree. -/
theorem no_completion_of_certifiedTree
    (P : Problem E C) (viable : State E → C → Bool) (choose : State E → Option E)
    (cert : CertifiedTree P viable choose ExecState ExecTree) :
    ¬ ∃ T, Completion P ⟨∅,0,0⟩ T := by
  have hvalid0 : validTree P viable choose cert.fuel
      (cert.exec.reflectState cert.initial) (cert.exec.reflectTree cert.fuel cert.tree) = true :=
    cert.exec.reflects cert.fuel cert.initial cert.tree cert.exec_valid
  have hvalid : validTree P viable choose cert.fuel ⟨∅,0,0⟩ (cert.exec.reflectTree cert.fuel cert.tree) = true := by
    rw [← cert.initial_reflect]
    exact hvalid0
  exact treeSoundness P viable choose cert.viable_sound cert.choose_sound
    cert.fuel ⟨∅,0,0⟩ (cert.exec.reflectTree cert.fuel cert.tree) hvalid

#print axioms no_completion_of_certifiedTree

end ExactCoverTreeReflection
