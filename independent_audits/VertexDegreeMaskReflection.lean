import E19m.PureTripleDegreeScan
import Mathlib.Tactic

open Finset E19Atomic E19AtomicMask E19Sat
open E19WeightedDegreeDeletion

namespace E19VertexDegreeMaskReflection

/-- Executable vertex-degree count from encoded parent-row masks. -/
def degBits (bs : List ℕ) (v : ℕ) : ℕ :=
  (bs.map fun m => if m.testBit v then 1 else 0).sum

/-- Executable vertex-degree sum of an encoded candidate line.  The finite sum over
`Finset.univ` is still kernel-evaluable because `Fin 13` is a small enumerable type. -/
def sigBits (bs : List ℕ) (b : ℕ) : ℕ :=
  Finset.univ.sum fun v : Fin 13 => if b.testBit v.val then degBits bs v.val else 0

theorem degBits_eq_deg {bs : List ℕ} (hwf : wfBlocks bs = true) (v : Fin 13) :
    degBits bs v.val = deg (bs.toFinset.image (decode 13)) v := by
  classical
  have hw := hwf
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hb, hnd⟩ := hw
  unfold degBits deg
  rw [Finset.card_filter]
  trans (∑ m ∈ bs.toFinset, (if m.testBit v.val = true then 1 else 0))
  · exact (List.sum_toFinset (fun m => if m.testBit v.val = true then 1 else 0) hnd).symm
  · rw [Finset.sum_image (dec_inj hb)]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hv : v ∈ decode 13 m <;> simp [decode] at hv ⊢

#print axioms degBits_eq_deg

theorem sigBits_eq_sig {bs : List ℕ} (hwf : wfBlocks bs = true) (x : Finset (Fin 13)) :
    sigBits bs (encode x) = sig (bs.toFinset.image (decode 13)) x := by
  classical
  unfold sigBits sig
  simp only [degBits_eq_deg hwf]
  have htest : ∀ v : Fin 13, ((encode x).testBit v.val = true) ↔ v ∈ x := by
    intro v
    exact testBit_encode x v
  have hfilter : Finset.univ.filter (fun v : Fin 13 => v ∈ x) = x := by
    ext v
    simp
  rw [← hfilter]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hxv : v ∈ x <;> simp [htest v, hxv]

#print axioms sigBits_eq_sig

end E19VertexDegreeMaskReflection
