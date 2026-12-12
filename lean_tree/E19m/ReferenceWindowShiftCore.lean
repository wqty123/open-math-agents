import E19m.UnorderedFamilyImageBridge
import Mathlib.Data.Nat.Bitwise

/-!
Minimal bitplane-window shift/equality interface for reference-target lookup.

Time or edge-event order is encoded in plane bit positions.  If a reference at `lane`
is claimed to align with a definition `delta` positions earlier, left-shifting the
window planes by `delta` aligns the older definition back to `lane`.  The shift amount
is only a scheduling hint: the bitwise equality itself is the soundness witness.
-/

namespace E19ReferenceWindowShiftCore

open E19PlaneGeometry E19UnorderedFamilyImageBridge

/-- Boolean comparison of all row/vertex planes after a fixed window shift. -/
def windowRowsEqualBits {n : ℕ}
    (child state : Fin n → Fin 13 → Nat) (active delta : Nat) : Bool :=
  (List.finRange n).all fun i =>
    vertices13.all fun x =>
      decide ((child i x &&& active) = ((state i x <<< delta) &&& active))

theorem windowRowsEqual_of_bits {n : ℕ}
    (child state : Fin n → Fin 13 → Nat) (active delta : Nat)
    (h : windowRowsEqualBits child state active delta = true) :
    ∀ i x, (child i x &&& active) = ((state i x <<< delta) &&& active) := by
  intro i x
  rw [windowRowsEqualBits, List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  rw [List.all_eq_true] at hi
  exact of_decide_eq_true (hi x (List.mem_finRange x))

theorem testBit_shifted_window_eq {a state active delta lane : Nat}
    (h : (a &&& active) = ((state <<< delta) &&& active))
    (hlane : active.testBit lane = true) (hd : delta ≤ lane) :
    a.testBit lane = state.testBit (lane - delta) := by
  have hbit := congrArg (fun z => z.testBit lane) h
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftLeft] at hbit
  simp [hlane, hd] at hbit
  exact hbit

/-- One-line semantic reflection of shifted-window bitplane equality. -/
theorem planeSet_eq_of_shifted_window
    (child state : Fin 13 → Nat) (active delta lane : Nat)
    (h : ∀ x, (child x &&& active) = ((state x <<< delta) &&& active))
    (hlane : active.testBit lane = true) (hd : delta ≤ lane) :
    planeSet child lane = planeSet state (lane - delta) := by
  ext x
  rw [mem_planeSet, mem_planeSet]
  constructor
  · intro hc
    rw [testBit_shifted_window_eq (h x) hlane hd] at hc
    exact hc
  · intro hs
    rw [testBit_shifted_window_eq (h x) hlane hd]
    exact hs

/-- Row-indexed semantic reflection: the entire decoded row-family at the reference
position is exactly the decoded row-family of the earlier aligned window state. -/
theorem familyAt_eq_of_windowRowsEqual {n : ℕ}
    (child state : Fin n → Fin 13 → Nat) (active delta lane : Nat)
    (h : ∀ i x, (child i x &&& active) = ((state i x <<< delta) &&& active))
    (hlane : active.testBit lane = true) (hd : delta ≤ lane) :
    familyAt child lane = familyAt state (lane - delta) := by
  have hfun : (fun i => planeSet (child i) lane) =
      (fun i => planeSet (state i) (lane - delta)) := by
    funext i
    exact planeSet_eq_of_shifted_window (child i) (state i) active delta lane
      (h i) hlane hd
  unfold familyAt
  rw [hfun]

#print axioms windowRowsEqual_of_bits
#print axioms planeSet_eq_of_shifted_window
#print axioms familyAt_eq_of_windowRowsEqual

end E19ReferenceWindowShiftCore
