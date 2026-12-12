import E19m.LowcliqueConflictReflection
import E19m.LowcliqueLegalCompute
import E19m.LowcliqueClearCert

open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
open E19LowcliqueCandidateTableCert E19LowcliquePairColumnCert E19LowcliqueConflictReflection E19LowcliqueClearCert E19LowcliqueLegalCompute

namespace E19LowcliqueLegalBitsetReflection

/-- Reflection-friendly row conflict mask, aliased to the computation-only implementation. -/
def rowForbidR : List Nat → Nat
  | [] => 0
  | b :: bs => rowForbidR bs ||| conflictBlockR b

theorem testBit_rowForbidR (row : List Nat) (i : Nat) :
    (rowForbidR row).testBit i = true ↔
      ∃ b ∈ row, (conflictBlockR b).testBit i = true := by
  induction row with
  | nil => simp [rowForbidR]
  | cons b bs ih =>
      unfold rowForbidR
      rw [Nat.testBit_or, Bool.or_eq_true_iff]
      constructor
      · intro h
        cases h with
        | inl hr =>
            obtain ⟨c,hc,hbit⟩ := ih.mp hr
            exact ⟨c, by simp [hc], hbit⟩
        | inr hb => exact ⟨b, by simp, hb⟩
      · intro h
        obtain ⟨c,hc,hbit⟩ := h
        simp at hc
        cases hc with
        | inl hcb =>
            subst hcb
            exact Or.inr hbit
        | inr hmem => exact Or.inl (ih.mpr ⟨c,hmem,hbit⟩)

theorem testBit_rowForbidR_iff_exists_conflict {row : List Nat} {i : Nat} (hi : i < ncand35) :
    (rowForbidR row).testBit i = true ↔
      ∃ b ∈ row, 2 ≤ popc (b &&& candAt i) := by
  rw [testBit_rowForbidR]
  constructor
  · rintro ⟨b,hb,hbit⟩
    exact ⟨b,hb,(testBit_conflictBlockR_iff_two_le_popc hi).mp hbit⟩
  · rintro ⟨b,hb,hconf⟩
    exact ⟨b,hb,(testBit_conflictBlockR_iff_two_le_popc hi).mpr hconf⟩

/-- Reflection-friendly legal bitset, aliased to the computation-only implementation. -/
def legalBitsetR (row : List Nat) (cost : Nat) : Nat :=
  costMask (23 - cost) &&& (allCandMask ^^^ rowForbidR row)

theorem allCandMask_eq : allCandMask = 2^2288 - 1 := by
  decide +kernel

theorem allCandMask_testBit {i : Nat} (hi : i < ncand35) :
    allCandMask.testBit i = true := by
  rw [allCandMask_eq, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi



theorem testBit_if_mask (c : Prop) [Decidable c] (m i : Nat) :
    (if c then m else 0).testBit i = (decide c && m.testBit i) := by
  by_cases hc : c <;> simp [hc]

theorem costMask_testBit {rem i : Nat} (hi : i < ncand35) :
    (costMask rem).testBit i = true ↔ costof (popc (candAt i)) ≤ rem := by
  have hv := candAt_valid_semantic hi
  have h3correct : sizeMask3.testBit i = decide (popc (candAt i) = 3) := by
    have h := sizeMask_correct hi ⟨by omega, by omega⟩ (sz := 3)
    simpa using h
  have h4correct : sizeMask4.testBit i = decide (popc (candAt i) = 4) := by
    have h := sizeMask_correct hi ⟨by omega, by omega⟩ (sz := 4)
    simpa using h
  have h5correct : sizeMask5.testBit i = decide (popc (candAt i) = 5) := by
    have h := sizeMask_correct hi ⟨by omega, by omega⟩ (sz := 5)
    simpa using h
  have hpcrange : popc (candAt i) = 3 ∨ popc (candAt i) = 4 ∨ popc (candAt i) = 5 := by
    omega
  rw [costMask, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true_iff, Bool.or_eq_true_iff]
  rw [testBit_if_mask, testBit_if_mask, testBit_if_mask]
  rcases hpcrange with hpc | hpc | hpc
  · have h3t : sizeMask3.testBit i = true := by simp [h3correct, hpc]
    have h4f : sizeMask4.testBit i = false := by
      have : sizeMask4.testBit i = decide (popc (candAt i) = 4) := h4correct
      simp [this, hpc]
    have h5f : sizeMask5.testBit i = false := by
      have : sizeMask5.testBit i = decide (popc (candAt i) = 5) := h5correct
      simp [this, hpc]
    simp [h3t, h4f, h5f, hpc, costof]
  · have h3f : sizeMask3.testBit i = false := by
      have : sizeMask3.testBit i = decide (popc (candAt i) = 3) := h3correct
      simp [this, hpc]
    have h4t : sizeMask4.testBit i = true := by simp [h4correct, hpc]
    have h5f : sizeMask5.testBit i = false := by
      have : sizeMask5.testBit i = decide (popc (candAt i) = 5) := h5correct
      simp [this, hpc]
    simp [h3f, h4t, h5f, hpc, costof]
  · have h3f : sizeMask3.testBit i = false := by
      have : sizeMask3.testBit i = decide (popc (candAt i) = 3) := h3correct
      simp [this, hpc]
    have h4f : sizeMask4.testBit i = false := by
      have : sizeMask4.testBit i = decide (popc (candAt i) = 4) := h4correct
      simp [this, hpc]
    have h5t : sizeMask5.testBit i = true := by simp [h5correct, hpc]
    simp [h3f, h4f, h5t, hpc, costof]

#print axioms costMask_testBit


/-- Extensional semantics of the reflected legal-candidate bitset. -/
theorem legalBitsetR_testBit {row : List Nat} {cost i : Nat} (hi : i < ncand35) :
    (legalBitsetR row cost).testBit i = true ↔
      costof (popc (candAt i)) ≤ 23 - cost ∧
        ¬ ∃ b ∈ row, 2 ≤ popc (b &&& candAt i) := by
  unfold legalBitsetR
  rw [Nat.testBit_and, Bool.and_eq_true_iff, Nat.testBit_xor, allCandMask_testBit hi]
  rw [costMask_testBit hi]
  have hfiff := testBit_rowForbidR_iff_exists_conflict (row := row) (i := i) hi
  have hxor : ((true ^^ (rowForbidR row).testBit i) = true) ↔
      ¬ ((rowForbidR row).testBit i = true) := by
    cases (rowForbidR row).testBit i <;> simp
  rw [hxor, hfiff]

#print axioms legalBitsetR_testBit


theorem legalBits_iff_semantic (row : List Nat) {c : Nat} (hc13 : c < 8192) :
    legalBits row c = true ↔
      3 ≤ popc c ∧ popc c ≤ 5 ∧
        (∀ u ∈ row, popc (c &&& u) ≤ 1) ∧
        costL row + costof (popc c) ≤ 23 := by
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨hc,h3⟩,h5⟩,hconf⟩,hcost⟩
    refine ⟨h3,h5,?_,hcost⟩
    intro u hu
    have hclear := hconf u hu
    have hlt : c &&& u < 8192 := by
      have hc2 : c < 2^13 := by norm_num at hc13 ⊢; exact hc13
      simpa [Nat.and_comm] using Nat.and_lt_two_pow (x := u) (y := c) (n := 13) hc2
    exact (clear_eq_zero_iff_popc_le_one hlt).mp hclear
  · rintro ⟨h3,h5,hconf,hcost⟩
    refine ⟨⟨⟨⟨hc13,h3⟩,h5⟩,?_⟩,hcost⟩
    intro u hu
    have hlt : c &&& u < 8192 := by
      have hc2 : c < 2^13 := by norm_num at hc13 ⊢; exact hc13
      simpa [Nat.and_comm] using Nat.and_lt_two_pow (x := u) (y := c) (n := 13) hc2
    exact (clear_eq_zero_iff_popc_le_one hlt).mpr (hconf u hu)

/-- Final bridge: reflected packed legal-bitset membership exactly agrees with the
semantic `legalBits` checker on the candidate represented by table index `i`. -/
theorem legalBitsetR_testBit_iff_legalBits {row : List Nat} {cost i : Nat}
    (hi : i < ncand35) (hcostrow : cost = costL row) :
    (legalBitsetR row cost).testBit i = true ↔ legalBits row (candAt i) = true := by
  have hvalid := candAt_valid_semantic hi
  have hbit := legalBitsetR_testBit (row := row) (cost := cost) (i := i) hi
  have hsemi := legalBits_iff_semantic row (c := candAt i) hvalid.1
  rw [hbit, hsemi]
  constructor
  · rintro ⟨hcostle,hnoconf⟩
    refine ⟨hvalid.2.1,hvalid.2.2,?_,?_⟩
    · intro u hu
      have hn : ¬ 2 ≤ popc (u &&& candAt i) := by
        intro htwo
        exact hnoconf ⟨u,hu,htwo⟩
      have hcomm : u &&& candAt i = candAt i &&& u := Nat.and_comm u (candAt i)
      rw [hcomm] at hn
      omega
    · have hpos : 0 < costof (popc (candAt i)) := by
        have hp := hvalid.2
        have hcases : popc (candAt i) = 3 ∨ popc (candAt i) = 4 ∨ popc (candAt i) = 5 := by omega
        rcases hcases with hpc | hpc | hpc <;> simp [costof, hpc]
      subst hcostrow
      omega
  · rintro ⟨h3,h5,hsmall,hcostsum⟩
    constructor
    · have hpos : 0 < costof (popc (candAt i)) := by
        have hcases : popc (candAt i) = 3 ∨ popc (candAt i) = 4 ∨ popc (candAt i) = 5 := by omega
        rcases hcases with hpc | hpc | hpc <;> simp [costof, hpc]
      subst hcostrow
      omega
    · rintro ⟨u,hu,htwo⟩
      have hcomm : u &&& candAt i = candAt i &&& u := Nat.and_comm u (candAt i)
      rw [hcomm] at htwo
      have hs := hsmall u hu
      omega

#print axioms legalBitsetR_testBit_iff_legalBits


/-- Candidate-index scan used by the kernel certificate.  Unlike `candList`, this never
iterates all 8192 masks and never reruns `legalBits` once the bitset is built. -/
def legalIndicesR (row : List Nat) (cost : Nat) : List Nat :=
  (List.range ncand35).filter fun i => (legalBitsetR row cost).testBit i

theorem mem_legalIndicesR {row : List Nat} {cost i : Nat} :
    i ∈ legalIndicesR row cost ↔
      i < ncand35 ∧ (legalBitsetR row cost).testBit i = true := by
  unfold legalIndicesR
  rw [List.mem_filter, List.mem_range]

theorem legalIndicesR_sound {row : List Nat} {cost i : Nat}
    (hcostrow : cost = costL row) (hi : i ∈ legalIndicesR row cost) :
    legalBits row (candAt i) = true := by
  have hmem := (mem_legalIndicesR.mp hi)
  exact (legalBitsetR_testBit_iff_legalBits hmem.1 hcostrow).mp hmem.2

/-- Completeness: every semantically legal addition mask is represented by a scanned
candidate-table index.  This is the key no-omission property; ordering is irrelevant. -/
theorem legalIndicesR_complete {row : List Nat} {cost b : Nat}
    (hcostrow : cost = costL row) (hb : legalBits row b = true) :
    ∃ i ∈ legalIndicesR row cost, candAt i = b := by
  have hbsem := (legalBits_iff_semantic row (c := b) (by
    simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb.1.1.1.1)).mp hb
  obtain ⟨i,hi,heq⟩ := candTable_complete (by
    simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb.1.1.1.1) hbsem.1 hbsem.2.1
  subst heq
  have hbit : (legalBitsetR row cost).testBit i = true := by
    exact (legalBitsetR_testBit_iff_legalBits hi hcostrow).mpr hb
  exact ⟨i, mem_legalIndicesR.mpr ⟨hi,hbit⟩, rfl⟩

#print axioms legalIndicesR_sound
#print axioms legalIndicesR_complete







end E19LowcliqueLegalBitsetReflection
