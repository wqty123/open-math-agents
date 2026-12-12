import E19m.FixedSlotColoringBridge

namespace E19Split

def activeFixedCompletionSlots (large : List Nat) : List Nat :=
  (fixedCompletionSlots large).filter fun x => x != 0

theorem bit_ne_zero (i : Nat) : bit i ≠ 0 := by
  rw [bit, Nat.one_shiftLeft]
  exact ne_of_gt (pow_pos (by decide : 0 < 2) i)

theorem pairMask_ne_zero (ij : Nat × Nat) : pairMask ij ≠ 0 := by
  intro h
  have hb : (pairMask ij).testBit ij.1 = true := by
    rw [pairMask, Nat.testBit_or]
    simp [bit, Nat.one_shiftLeft, Nat.testBit_two_pow]
  rw [h] at hb
  simp at hb

theorem filter_fixedPairSlots_eq_implicitPairBlocks_go (blocks : List Nat) :
    ∀ l : List (Nat × Nat),
      ((l.map fun ij => if coverCount blocks (pairMask ij) = 0 then pairMask ij else 0).filter fun x => x != 0) =
      l.filterMap fun ij => if coverCount blocks (pairMask ij) = 0 then some (pairMask ij) else none
  | [] => rfl
  | ij :: rest => by
    by_cases hcov : coverCount blocks (pairMask ij) = 0
    · simp [hcov, pairMask_ne_zero ij, filter_fixedPairSlots_eq_implicitPairBlocks_go blocks rest]
    · simp [hcov, filter_fixedPairSlots_eq_implicitPairBlocks_go blocks rest]

theorem filter_fixedPairSlots_eq_implicitPairBlocks (blocks : List Nat) :
    ((fixedPairSlots blocks).filter fun x => x != 0) = implicitPairBlocks 13 blocks := by
  rw [fixedPairSlots, implicitPairBlocks]
  exact filter_fixedPairSlots_eq_implicitPairBlocks_go blocks (pairIndicesX 13)

theorem filter_padLargeSlots_eq_self (large : List Nat)
    (hne : large.all (fun x => x != 0) = true) :
    (padLargeSlots large).filter (fun x => x != 0) = large := by
  rw [padLargeSlots, List.filter_append]
  have hrep : (List.replicate (11 - large.length) 0).filter (fun x => x != 0) = [] := by
    induction 11 - large.length <;> simp [List.replicate]
  rw [hrep, List.append_nil]
  induction large with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hne
    simp [hne.1, ih hne.2]

theorem activeFixedCompletionSlots_eq_completeBlocks (large : List Nat)
    (hne : large.all (fun x => x != 0) = true) :
    activeFixedCompletionSlots large = completeBlocks 13 large := by
  rw [activeFixedCompletionSlots, fixedCompletionSlots, completeBlocks,
    List.filter_append, filter_padLargeSlots_eq_self large hne,
    filter_fixedPairSlots_eq_implicitPairBlocks]

/-- Color expected at fixed slot `i` when `packed` stores colors only for nonzero/active
fixed slots in increasing slot order.  Inactive slots receive color zero; they are empty
objects and therefore cannot participate in collisions. -/
def fixedColorOfActivePacked (fixedBlocks : List Nat) (packed i : Nat) : Nat :=
  if fixedBlocks.getD i 0 = 0 then 0
  else colorAt packed (((fixedBlocks.take i).filter fun x => x != 0).length)

#print axioms activeFixedCompletionSlots_eq_completeBlocks

end E19Split
