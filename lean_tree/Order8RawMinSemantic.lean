import Order8SemanticInstance
import Order8RawMinCost21Cert

/-!
# Semantic problem and viability filter for the order-8 `m≥9` cost-21 scan

Unlike the six exceptional shape scans, this problem is unshaped: shape accumulators are zero.
The only semantic pruning facts are the per-core-vertex incidence cap `≤5` and the stricter
total incidence cost cap `≤21` forced by the presence of an extra large block when `m≥9`.
-/

namespace Order8RawMinSemantic

open Order8BitDFS ExactCoverTreeReflection Order8SemanticReflection Order8RawMinScan

/-- Unshaped order-8 exact-cover problem with cost cap 21. -/
def core21Problem : Problem (Fin 23) (Fin 79) where
  edgeSet c := edgeSetOfMask (candEdges.getD c.val 0)
  shape _ := 0
  target := 0
  shapeVec _ _ := 0
  targetVec _ := 0
  shapeVec_eq_digit := by
    intro c i
    simp [anib]
  targetVec_eq_digit := by
    intro i
    simp [anib]
  targetVec_lt_base := by
    intro i
    decide
  aux c := candIncAdd.getD c.val 0
  auxVec c i := anib (candIncAdd.getD c.val 0) i
  auxBound _ := 5
  auxVec_eq_digit := by
    intro c i
    rfl
  auxBound_lt_base := by
    intro i
    decide
  auxValid x := incOk x = true ∧ lcost x ≤ 21
  edge_nonempty := by
    intro c
    fin_cases c <;> decide

/-- Semantic viability for the stricter `m≥9` scan. -/
def core21Viable (st : State (Fin 23)) (c : Fin 79) : Bool :=
  let inc' := st.auxAcc + candIncAdd.getD c.val 0
  incOk inc' && lcost inc' ≤ 21

/-- Incidence-cap pruning is sound for every candidate of a semantic completion. -/
theorem core21_incOk_step_of_completion
    (st : State (Fin 23)) (T : Finset (Fin 79)) (c : Fin 79)
    (hcomp : Completion core21Problem st T) (hcT : c ∈ T) :
    incOk (st.auxAcc + candIncAdd.getD c.val 0) = true := by
  have hd (i : Nat) :
      Order8BitDFS.nib (st.auxAcc + candIncAdd.getD c.val 0) i ≤ 5 := by
    rw [incNib_eq_anib]
    exact step_aux_digit_le_bound_of_completion
      core21Problem st T c hcomp hcT i
  unfold incOk
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨hd 0, hd 1⟩, hd 2⟩, hd 3⟩, hd 4⟩, hd 5⟩, hd 6⟩, hd 7⟩

/-- Each incidence digit of a partial step is below the corresponding final completion digit. -/
theorem core21_step_aux_digit_le_total_digit_of_completion
    (st : State (Fin 23)) (T : Finset (Fin 79)) (c : Fin 79)
    (hcomp : Completion core21Problem st T) (hcT : c ∈ T) (i : Nat) :
    Order8BitDFS.nib (st.auxAcc + candIncAdd.getD c.val 0) i ≤
      Order8BitDFS.nib (st.auxAcc + ∑ x ∈ T, candIncAdd.getD x.val 0) i := by
  rw [incNib_eq_anib, incNib_eq_anib]
  let P := core21Problem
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
theorem core21_lcost_step_le_total_of_completion
    (st : State (Fin 23)) (T : Finset (Fin 79)) (c : Fin 79)
    (hcomp : Completion core21Problem st T) (hcT : c ∈ T) :
    lcost (st.auxAcc + candIncAdd.getD c.val 0) ≤
      lcost (st.auxAcc + ∑ x ∈ T, candIncAdd.getD x.val 0) := by
  have hd (i : Nat) := costNib_mono
    (core21_step_aux_digit_le_total_digit_of_completion st T c hcomp hcT i)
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

/-- Cost pruning at cap 21 is sound for every candidate of a semantic completion. -/
theorem core21_lcost_step_le21_of_completion
    (st : State (Fin 23)) (T : Finset (Fin 79)) (c : Fin 79)
    (hcomp : Completion core21Problem st T) (hcT : c ∈ T) :
    lcost (st.auxAcc + candIncAdd.getD c.val 0) ≤ 21 := by
  have hcosttotal : lcost (st.auxAcc + ∑ x ∈ T, candIncAdd.getD x.val 0) ≤ 21 := by
    rcases hcomp with ⟨_,_,_,_,hauxValid,_,_⟩
    exact hauxValid.2
  exact le_trans (core21_lcost_step_le_total_of_completion st T c hcomp hcT) hcosttotal

/-- Full viability soundness for the unshaped cost-21 scan. -/
theorem core21ViableSound : ViableSound core21Problem core21Viable := by
  intro st T c hcomp hcT
  unfold core21Viable
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨core21_incOk_step_of_completion st T c hcomp hcT,
    core21_lcost_step_le21_of_completion st T c hcomp hcT⟩

#print axioms core21ViableSound

end Order8RawMinSemantic
