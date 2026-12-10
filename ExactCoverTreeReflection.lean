import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Minimal semantic reflection interface for exact-cover search trees

This file separates the mathematical meaning of an exact-cover recursion tree from the concrete
bitmask representation.  It is deliberately an interface artifact: the final theorem exposes the
exact soundness obligation that a bit-level validated tree must satisfy, without hiding that
obligation behind an axiom or a `sorry`.
-/

namespace ExactCoverTreeReflection

variable {E C : Type*} [DecidableEq E] [DecidableEq C] [Fintype E] [Fintype C]
variable {ExecState ExecTree : Type*}

/-- Exact-cover problem data. `shape` is a scalar exact accumulator; packed shape-count vectors
can instantiate it. -/
structure Problem (E C : Type*) [DecidableEq E] [DecidableEq C] [Fintype E] [Fintype C] where
  edgeSet : C → Finset E
  shape : C → Nat
  /-- Additive auxiliary accumulator available to pruning predicates (for example packed incidence counts). -/
  aux : C → Nat
  /-- Final validity constraint on the total additive auxiliary accumulator. -/
  auxValid : Nat → Prop
  target : Nat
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
  P.auxValid (st.auxAcc + (∑ c ∈ T, P.aux c))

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
  rcases hcomp with ⟨hdisjCovered,hpair,hunion,hshape,hauxValid⟩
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
  · rw [step]
    change P.auxValid ((st.auxAcc + P.aux c) + (∑ x ∈ T.erase c, P.aux x))
    rw [Nat.add_assoc, hsplit_aux]
    exact hauxValid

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
