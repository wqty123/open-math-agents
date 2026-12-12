import Order8RawMinSemantic

/-!
# Raw-minimum-option choice oracle for the order-8 cost-21 scan

The oracle is intentionally defined from a bounded bitmask representation when one exists.
On states arising from executable bitstates that representation is unique, so oracle reflection
is exact.  Away from such states the oracle falls back to the minimum uncovered edge; this keeps
the global `ChooseOracle` law total without affecting executable reflection.
-/

namespace Order8RawMinSemantic

open Order8BitDFS ExactCoverTreeReflection Order8SemanticReflection Order8RawMinScan

/-- Semantic edge masks are injective on masks bounded by the 23-bit full edge mask. -/
theorem edgeSetOfMask_inj_of_le_fullEdges {a b : Nat}
    (ha : a ≤ fullEdges) (hb : b ≤ fullEdges)
    (h : edgeSetOfMask a = edgeSetOfMask b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 23
  · let e : Fin 23 := ⟨i,hi⟩
    have hmem : e ∈ edgeSetOfMask a ↔ e ∈ edgeSetOfMask b := by
      rw [h]
    rw [mem_edgeSetOfMask, mem_edgeSetOfMask] at hmem
    change a.testBit i = true ↔ b.testBit i = true at hmem
    cases ha_bit : a.testBit i <;> cases hb_bit : b.testBit i
    · rfl
    · have hcon : false = true := by
        simpa [ha_bit, hb_bit] using hmem
      simp at hcon
    · have hcon : true = false := by
        simpa [ha_bit, hb_bit] using hmem
      simp at hcon
    · rfl
  · have hi23 : 23 ≤ i := Nat.le_of_not_lt hi
    have hfull : fullEdges < 2^23 := by decide
    have hpow : 2^23 ≤ 2^i := Nat.pow_le_pow_right (by decide) hi23
    have ha_i : a.testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (lt_of_le_of_lt ha hfull) hpow)
    have hb_i : b.testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (lt_of_le_of_lt hb hfull) hpow)
    rw [ha_i,hb_i]

#print axioms edgeSetOfMask_inj_of_le_fullEdges

/-- If a bounded coverage mask is not full, raw-minimum scan returns an edge rather than sentinel. -/
theorem chooseRawMin_lt_of_cov_ne_full (cov : Nat)
    (hbound : cov ≤ fullEdges) (hne : cov ≠ fullEdges) :
    chooseRawMin cov < 23 := by
  by_contra hnotlt
  have hge : 23 ≤ chooseRawMin cov := Nat.le_of_not_lt hnotlt
  -- the scan never goes beyond 23 by bounded recursion; prove by exhaustive invariant cases
  have hle : chooseRawMin cov ≤ 23 := by
    have h := chooseRawMinStep_uncovered_invariant 23 0 cov 23 (by omega) (Or.inl rfl)
    unfold chooseRawMin
    rcases h with h23 | hgood
    · omega
    · omega
  have h23 : chooseRawMin cov = 23 := le_antisymm hle hge
  have hcovered := chooseRawMin_eq23_all_covered cov h23
  have hfull : cov = fullEdges := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 23
    · rw [hcovered i hi, fullEdges_testBit_of_lt i hi]
    · have hi23 : 23 ≤ i := Nat.le_of_not_lt hi
      have hfullbound : fullEdges < 2^23 := by decide
      have hpow : 2^23 ≤ 2^i := Nat.pow_le_pow_right (by decide) hi23
      have hcovbit : cov.testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (lt_of_le_of_lt hbound hfullbound) hpow)
      have hfullbit : fullEdges.testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hfullbound hpow)
      rw [hcovbit,hfullbit]
  exact hne hfull

#print axioms chooseRawMin_lt_of_cov_ne_full

/-- Semantic raw-minimum choice oracle. -/
noncomputable def chooseRawMinOracle (st : State (Fin 23)) : Option (Fin 23) := by
  classical
  exact if hne : (uncoveredEdges st).Nonempty then
    let fallback := (uncoveredEdges st).min' hne
    if hrep : ∃ cov : Nat, cov ≤ fullEdges ∧ edgeSetOfMask cov = st.covered then
      let cov := Classical.choose hrep
      let r := chooseRawMin cov
      if hr : r < 23 then some ⟨r,hr⟩ else some fallback
    else some fallback
  else none

/-- The raw-minimum oracle satisfies the exact-cover choice-oracle law. -/
theorem chooseRawMinOracle_sound : ChooseOracle chooseRawMinOracle := by
  constructor
  · intro st e he
    classical
    unfold chooseRawMinOracle at he
    by_cases hne : (uncoveredEdges st).Nonempty
    · rw [dif_pos hne] at he
      by_cases hrep : ∃ cov : Nat, cov ≤ fullEdges ∧ edgeSetOfMask cov = st.covered
      · rw [dif_pos hrep] at he
        let cov := Classical.choose hrep
        have hcovspec := Classical.choose_spec hrep
        by_cases hr : chooseRawMin cov < 23
        · rw [dif_pos hr] at he
          have hereq : e = ⟨chooseRawMin cov,hr⟩ := (Option.some.inj he).symm
          subst e
          intro hcovered
          have hbittrue : cov.testBit (chooseRawMin cov) = true := by
            have hmem : (⟨chooseRawMin cov,hr⟩ : Fin 23) ∈ edgeSetOfMask cov := by
              rw [hcovspec.2]
              exact hcovered
            exact (mem_edgeSetOfMask _ _).mp hmem
          have hbitfalse := chooseRawMin_uncovered_of_lt cov _ rfl hr
          rw [hbittrue] at hbitfalse
          simp at hbitfalse
        · rw [dif_neg hr] at he
          have hemin : e = (uncoveredEdges st).min' hne := (Option.some.inj he).symm
          rw [hemin]
          have hmem : (uncoveredEdges st).min' hne ∈ uncoveredEdges st := Finset.min'_mem _ _
          exact (Finset.mem_filter.mp hmem).2
      · rw [dif_neg hrep] at he
        have hemin : e = (uncoveredEdges st).min' hne := (Option.some.inj he).symm
        rw [hemin]
        have hmem : (uncoveredEdges st).min' hne ∈ uncoveredEdges st := Finset.min'_mem _ _
        exact (Finset.mem_filter.mp hmem).2
    · rw [dif_neg hne] at he
      cases he
  · intro st hnone
    classical
    unfold chooseRawMinOracle at hnone
    by_cases hne : (uncoveredEdges st).Nonempty
    · rw [dif_pos hne] at hnone
      by_cases hrep : ∃ cov : Nat, cov ≤ fullEdges ∧ edgeSetOfMask cov = st.covered
      · rw [dif_pos hrep] at hnone
        let cov := Classical.choose hrep
        by_cases hr : chooseRawMin cov < 23
        · rw [dif_pos hr] at hnone
          cases hnone
        · rw [dif_neg hr] at hnone
          cases hnone
      · rw [dif_neg hrep] at hnone
        cases hnone
    · apply Finset.eq_univ_of_forall
      intro e
      by_contra henot
      have hmem : e ∈ uncoveredEdges st := by
        simp [uncoveredEdges, henot]
      exact hne ⟨e,hmem⟩

#print axioms chooseRawMinOracle_sound


/-- Oracle/executable equality on reflected bitstates, in the flexible form needed by
finite-option reflection. -/
theorem exists_chooseRawMinOracle_reflect
    (st : BitState) (hbound : st.cov ≤ fullEdges) (hnotfull : st.cov ≠ fullEdges) :
    ∃ e : Fin 23,
      chooseRawMinOracle (reflectBitState st) = some e ∧
      e.val = chooseRawMin st.cov := by
  classical
  have hrlt : chooseRawMin st.cov < 23 := chooseRawMin_lt_of_cov_ne_full st.cov hbound hnotfull
  let e0 : Fin 23 := ⟨chooseRawMin st.cov,hrlt⟩
  have hbitfalse := chooseRawMin_uncovered_of_lt st.cov _ rfl hrlt
  have hnotcovered : e0 ∉ (reflectBitState st).covered := by
    intro hmem
    have hbittrue : st.cov.testBit e0.val = true := (mem_edgeSetOfMask _ _).mp hmem
    rw [hbittrue] at hbitfalse
    simp at hbitfalse
  have hne : (uncoveredEdges (reflectBitState st)).Nonempty := by
    refine ⟨e0,?_⟩
    simp [uncoveredEdges, hnotcovered]
  have hrep : ∃ cov : Nat, cov ≤ fullEdges ∧ edgeSetOfMask cov = (reflectBitState st).covered := by
    exact ⟨st.cov,hbound,rfl⟩
  refine ⟨e0,?_,rfl⟩
  unfold chooseRawMinOracle
  rw [dif_pos hne, dif_pos hrep]
  let cov := Classical.choose hrep
  have hcovspec := Classical.choose_spec hrep
  have hcoeq : cov = st.cov := by
    apply edgeSetOfMask_inj_of_le_fullEdges hcovspec.1 hbound
    exact hcovspec.2
  have hcovlt : chooseRawMin cov < 23 := by
    rw [hcoeq]
    exact hrlt
  rw [dif_pos hcovlt]
  congr 1
  apply Fin.ext
  simp [e0, hcoeq, cov]

#print axioms exists_chooseRawMinOracle_reflect

end Order8RawMinSemantic
