import E19m.QuickScanMaskReflection
import Mathlib.Tactic

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19SatCheckNodeWith

/-- Candidate-loop checker parameterized by its acceptance predicate.
This isolates witness-order alignment from the particular legality/scan filter. -/
def checkNodeWith (accept : (ℕ × ℕ) → Bool)
    (core candL perms : List Nat) (mem : List Nat → Bool) (bs : List Nat) :
    List (Nat × Nat) → List (Nat × List Nat) → Bool
  | [], _ => true
  | bc :: cs, ws =>
    if accept bc then
      match ws with
      | w :: ws' => attemptOK core candL perms mem bs bc.1 w &&
          checkNodeWith accept core candL perms mem bs cs ws'
      | [] => false
    else checkNodeWith accept core candL perms mem bs cs ws

theorem checkNodeWith_sound {accept : (ℕ × ℕ) → Bool}
    {core candL perms : List Nat} {mem : List Nat → Bool} {bs : List Nat} :
    ∀ (cs : List (Nat × Nat)) (ws : List (Nat × List Nat)),
      checkNodeWith accept core candL perms mem bs cs ws = true →
      ∀ bc ∈ cs, accept bc = true →
        ∃ w, attemptOK core candL perms mem bs bc.1 w = true := by
  intro cs
  induction cs with
  | nil => intro _ _ b hb; simp at hb
  | cons c cs ih =>
    intro ws h b hb hl
    unfold checkNodeWith at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [if_pos hl] at h
      cases ws with
      | nil => exact absurd h (by simp)
      | cons w ws' =>
        simp only [Bool.and_eq_true] at h
        exact ⟨w, h.1⟩
    · by_cases hc : accept c = true
      · rw [if_pos hc] at h
        cases ws with
        | nil => exact absurd h (by simp)
        | cons w ws' =>
          simp only [Bool.and_eq_true] at h
          exact ih ws' h.2 b hb' hl
      · rw [if_neg hc] at h
        exact ih ws h b hb' hl

/-- SI scan acceptance over the complete parent row list. -/
def acceptSI (bs : List Nat) (bc : ℕ × Nat) : Bool :=
  E19QuickScanMaskReflection.quickScanMask bs bc.1

def checkNodeSI (core candL perms : List Nat) (mem : List Nat → Bool) (bs : List Nat) :
    List (Nat × Nat) → List (Nat × List Nat) → Bool :=
  checkNodeWith (acceptSI bs) core candL perms mem bs

theorem checkNodeSI_sound {core candL perms : List Nat} {mem : List Nat → Bool} {bs : List Nat}
    {cs : List (Nat × Nat)} {ws : List (Nat × List Nat)}
    (h : checkNodeSI core candL perms mem bs cs ws = true)
    {bc : ℕ × Nat} (hbc : bc ∈ cs)
    (hscan : E19QuickScanMaskReflection.quickScanMask bs bc.1 = true) :
    ∃ w, attemptOK core candL perms mem bs bc.1 w = true :=
  checkNodeWith_sound cs ws h bc hbc hscan

#print axioms checkNodeWith_sound
#print axioms checkNodeSI_sound

end E19SatCheckNodeWith
