import E19m.TerminalCompute
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.EquivFin

open Finset E19Atomic

namespace E19AtomicMask

open Finset


/-! ### Bit-level relabeling -/

theorem testBit_applyPosGo (w b j : ℕ) :
    ∀ (L : List ℕ) (acc : ℕ), (applyPosGo w b L acc).testBit j = true ↔
      acc.testBit j = true ∨ ∃ i ∈ L, b.testBit i = true ∧ pos w i = j := by
  intro L
  induction L with
  | nil => intro acc; simp [applyPosGo]
  | cons i is ih =>
    intro acc
    rw [applyPosGo, ih]
    by_cases hb : b.testBit i = true
    · simp only [hb, if_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨k, hk, hbk, hpk⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, Or.inl rfl, hb, h⟩
        · exact Or.inr ⟨k, Or.inr hk, hbk, hpk⟩
      · rintro (h | ⟨k, (rfl | hk), hbk, hpk⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hpk)
        · exact Or.inr ⟨k, hk, hbk, hpk⟩
    · simp only [hb, if_false, List.mem_cons]
      constructor
      · rintro (h | ⟨k, hk, hbk, hpk⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, Or.inr hk, hbk, hpk⟩
      · rintro (h | ⟨k, (rfl | hk), hbk, hpk⟩)
        · exact Or.inl h
        · exact absurd hbk hb
        · exact Or.inr ⟨k, hk, hbk, hpk⟩

theorem testBit_applyMaskPos (n w b j : ℕ) :
    (applyMaskPos n w b).testBit j = true ↔ ∃ i < n, b.testBit i = true ∧ pos w i = j := by
  rw [applyMaskPos, testBit_applyPosGo]
  simp [List.mem_range]

/-! ### Semantic permutation from `permOK` -/

def posFun {n : ℕ} (hn : 0 < n) (w : ℕ) (i : Fin n) : Fin n :=
  if h : pos w i.val < n then ⟨pos w i.val, h⟩ else ⟨0, hn⟩

theorem permOK_spec {n w : ℕ} (h : permOK n w = true) :
    (∀ i < n, pos w i < n) ∧ (∀ i < n, ∀ j < n, pos w i = pos w j → i = j) := by
  simp only [permOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  refine ⟨fun i hi => (h i hi).1, fun i hi j hj hij => ?_⟩
  rcases (h i hi).2 j hj with e | e
  · exact e
  · exact absurd hij e

theorem posFun_val {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) (i : Fin n) :
    (posFun hn w i).val = pos w i.val := by
  simp [posFun, (permOK_spec h).1 i.val i.isLt]

theorem posFun_injective {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) :
    Function.Injective (posFun hn w) := by
  intro i j hij
  have := congrArg Fin.val hij
  rw [posFun_val hn h, posFun_val hn h] at this
  exact Fin.ext ((permOK_spec h).2 _ i.isLt _ j.isLt this)

noncomputable def posEquiv {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) : Fin n ≃ Fin n :=
  Equiv.ofBijective (posFun hn w) (Finite.injective_iff_bijective.mp (posFun_injective hn h))

