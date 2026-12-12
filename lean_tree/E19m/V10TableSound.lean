import E19m.V10TableCheck
import E19m.PackedTrieSound

open E19PackedStatic E19V10TableCheck E19PackedTrieSound

namespace E19V10TableSound

def invEntryOK (candM candT ncand i : ℕ) : Prop :=
  let ent := bits candT (i*24) 24
  let mask := ent &&& 8191
  let idx := ent >>> 13
  idx < ncand ∧ bits candM (idx*13) 13 = mask

/-- Extraction of per-entry inverse-table validity from the Boolean consistency checker. -/
theorem checkSortedInvStep_sound (candM candT ncand : ℕ) :
    ∀ fuel j, checkSortedInvStep candM candT ncand fuel j = true →
      ∀ i, j ≤ i → i < j+fuel → invEntryOK candM candT ncand i
  | 0, j, _, i, _, hi => by omega
  | fuel+1, j, h, i, hji, hi => by
    unfold checkSortedInvStep at h
    have h1 := Bool.and_eq_true_iff.mp h
    have h12 := Bool.and_eq_true_iff.mp h1.1
    have hok : (let ent := bits candT (j*24) 24
      let mask := ent &&& 8191
      let idx := ent >>> 13
      idx < ncand ∧ bits candM (idx*13) 13 = mask) := by
      simpa [decide_eq_true_eq] using h12.1
    have hrest := h1.2
    by_cases hij : i = j
    · subst i
      unfold invEntryOK
      exact hok
    · exact checkSortedInvStep_sound candM candT ncand fuel (j+1) hrest i (by omega) (by omega)

theorem checkSortedInv_sound (candM candT ncand : ℕ)
    (h : checkSortedInv candM candT ncand = true) :
    ∀ i, i < ncand → invEntryOK candM candT ncand i := by
  intro i hi
  exact checkSortedInvStep_sound candM candT ncand ncand 0 h i (Nat.zero_le _) (by simpa using hi)

/-- Positive semantic correctness of `lookupCand`: a non-sentinel answer is in range
and its candidate-mask table entry really is the queried mask. -/
theorem lookupCand_correct (candM candT ncand mask : ℕ)
    (hcheck : checkSortedInv candM candT ncand = true)
    (h : lookupCand candT ncand mask ≠ 1023) :
    lookupCand candT ncand mask < ncand ∧
      bits candM ((lookupCand candT ncand mask)*13) 13 = mask := by
  unfold lookupCand at h
  obtain ⟨i, _hlo, hhi, hmask, hres⟩ := lookupCandStep_sound candT ncand mask 10 0 ncand h
  have hv := checkSortedInv_sound candM candT ncand hcheck i hhi
  unfold invEntryOK at hv
  unfold lookupCand
  rw [hres]
  constructor
  · exact hv.1
  · exact hv.2.trans hmask

/-- Sparse inverse lookup with reverse validation.  The table itself is an untrusted oracle:
a non-sentinel answer is sound because the candidate mask is checked backward before return. -/
def lookupSparseChecked (candM sparseInv ncand mask : ℕ) : ℕ :=
  let idx := bits sparseInv (mask*10) 10
  if decide (idx < ncand) && bits candM (idx*13) 13 = mask then idx else 1023

theorem lookupSparseChecked_correct (candM sparseInv ncand mask : ℕ)
    (h : lookupSparseChecked candM sparseInv ncand mask ≠ 1023) :
    lookupSparseChecked candM sparseInv ncand mask < ncand ∧
      bits candM ((lookupSparseChecked candM sparseInv ncand mask)*13) 13 = mask := by
  unfold lookupSparseChecked at h ⊢
  set idx := bits sparseInv (mask*10) 10
  by_cases hok : decide (idx < ncand) && bits candM (idx*13) 13 = mask
  · have hp : idx < ncand ∧ bits candM (idx*13) 13 = mask := by
      simpa [decide_eq_true_eq] using hok
    simp [hp]
  · simp [hok] at h


end E19V10TableSound

#print axioms E19V10TableSound.lookupCand_correct
#print axioms E19V10TableSound.lookupSparseChecked_correct
