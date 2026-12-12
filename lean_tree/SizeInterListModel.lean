import SizeInterMaximality
import SizeInterPassAlgebra

namespace SizeInterListModel

variable {V : Type} [DecidableEq V]
open SizeInterMaximality

def interIndicator (m L : Finset V) : Nat :=
  if m ≠ L ∧ Intersects m L then 1 else 0

def interCountList (lines : List (Finset V)) (L : Finset V) : Nat :=
  (lines.map fun m => interIndicator m L).sum

theorem interCountList_eq_interCount
    (lines : List (Finset V)) (F : Finset (Finset V)) (L : Finset V)
    (hnd : lines.Nodup) (hset : lines.toFinset = F) :
    interCountList lines L = interCount F L := by
  unfold interCountList interCount
  rw [← hset]
  exact (List.sum_toFinset (fun m => interIndicator m L) hnd).symm

/-- Finite list-indexed form of the tied-size comparison used by the scan. -/
def IndexedTiedPass (lines : List (Finset V)) (x : Finset V) : Prop :=
  ∀ i (hi : i < lines.length), (lines[i]).card = x.card →
    interCountList lines x ≥
      interCountList lines lines[i] + (if Intersects lines[i] x then 1 else 0)

theorem indexedTiedPass_iff_tiedPass
    (lines : List (Finset V)) (F : Finset (Finset V)) (x : Finset V)
    (hnd : lines.Nodup) (hset : lines.toFinset = F) :
    IndexedTiedPass lines x ↔ TiedPass F x := by
  constructor
  · intro h m hmF hcard
    have hmList : m ∈ lines := by
      rw [← List.mem_toFinset, hset]
      exact hmF
    rcases (List.mem_iff_getElem.mp hmList) with ⟨i, hi, rfl⟩
    have hiPass := h i hi hcard
    rw [interCountList_eq_interCount lines F x hnd hset,
      interCountList_eq_interCount lines F lines[i] hnd hset] at hiPass
    exact hiPass
  · intro h i hi hcard
    have hmF : lines[i] ∈ F := by
      rw [← hset]
      exact List.mem_toFinset.mpr (List.getElem_mem hi)
    have ht := h lines[i] hmF hcard
    rw [interCountList_eq_interCount lines F x hnd hset,
      interCountList_eq_interCount lines F lines[i] hnd hset]
    exact ht

open SizeInterPassAlgebra

/-- Repackage the list-indexed comparison in `Fin n` form and apply the exact
single-maximum algebra.  The maximum witnesses are supplied by the bitplane validation
layer; this theorem performs the semantic reindexing. -/
theorem indexedTiedPass_iff_single_maximum
    (lines : List (Finset V)) (x : Finset V) (mb : Nat)
    (hmax : ∀ i : Fin lines.length,
      (lines[i]).card = x.card → interCountList lines lines[i] ≤ mb)
    (hexists : ∃ i : Fin lines.length,
      (lines[i]).card = x.card ∧ interCountList lines lines[i] = mb) :
    IndexedTiedPass lines x ↔
      interCountList lines x ≥ mb ∧
        (interCountList lines x ≠ mb ∨
          ¬ ∃ i : Fin lines.length,
            (lines[i]).card = x.card ∧ interCountList lines lines[i] = mb ∧
              Intersects lines[i] x) := by
  let base : Fin lines.length → Nat := fun i => interCountList lines lines[i]
  let ic : Fin lines.length → Bool := fun i => decide (Intersects lines[i] x)
  let tied : Fin lines.length → Prop := fun i => (lines[i]).card = x.card
  have hline :
      (∀ i : Fin lines.length, tied i →
        interCountList lines x ≥ base i + (if ic i then 1 else 0)) ↔
      interCountList lines x ≥ mb ∧
        (interCountList lines x ≠ mb ∨
          ¬ ∃ i : Fin lines.length, tied i ∧ base i = mb ∧ ic i = true) :=
    tied_pass_iff_single_maximum base ic tied mb (interCountList lines x) hmax hexists
  have hline' :
      (∀ i : Fin lines.length, tied i →
        interCountList lines x ≥ base i + (if ic i then 1 else 0)) ↔
      interCountList lines x ≥ mb ∧
        (interCountList lines x ≠ mb ∨
          ¬ ∃ i : Fin lines.length,
            (lines[i]).card = x.card ∧ interCountList lines lines[i] = mb ∧
              Intersects lines[i] x) := by
    simpa [base, ic, tied] using hline
  rw [← hline']
  constructor
  · intro h i hti
    have hh := h i.val i.isLt hti
    by_cases hix : Intersects lines[i] x
    · have hic : ic i = true := decide_eq_true hix
      simp [base, ic, tied, hic]
      exact hh
    · have hic : ic i = false := decide_eq_false hix
      simp [base, ic, tied, hic]
      exact hh
  · intro h i hi hcard
    let ii : Fin lines.length := ⟨i, hi⟩
    have hh := h ii hcard
    by_cases hix : Intersects lines[i] x
    · have hic : ic ii = true := decide_eq_true hix
      simp [base, ic, tied, ii, hic] at hh
      exact hh
    · have hic : ic ii = false := decide_eq_false hix
      simp [base, ic, tied, ii, hic] at hh
      exact hh

#print axioms indexedTiedPass_iff_single_maximum

#print axioms indexedTiedPass_iff_tiedPass

end SizeInterListModel
