import E19m.TerminalCompute
import E19m.SatTarget

/-!
Fast positional-permutation lookup for exact-target saturation certificates.

The certificate semantics use `perms.getD`; list lookup is linear and dominates kernel cost
for hard cores with thousands of permutations.  Here the same positional permutation table is
repackaged as fixed-width chunks with logarithmically smaller lookup depth.  A small finite
reflection fact (`permFastAt i = perms.getD i 0` inside range) transports the fast
kernel-checked rows back to the semantic `satOKTarget` checker.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E E19SatTarget E19TargetViability

namespace E19FastSatTarget

theorem all_append_true {f : Nat → Bool} {xs ys : List Nat} :
    xs.all f = true → ys.all f = true → (xs ++ ys).all f = true := by
  intro hx hy
  rw [List.all_append, Bool.and_eq_true]
  exact ⟨hx, hy⟩

theorem all_map_range_of_pointwise (f : Nat → Nat) (P : Nat → Bool) (n : Nat)
    (h : ∀ i, i < n → P (f i) = true) :
    ((List.range n).map f).all P = true := by
  rw [List.all_eq_true]
  intro x hx
  rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
  exact h i (List.mem_range.mp hi)

theorem getD_map_range_nat (f : Nat → Nat) (n i : Nat) (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  have hlen : i < ((List.range n).map f).length := by simpa using hi
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_range]

theorem attemptOKFast_sound {core candL perms : List Nat} {permCount : Nat} {permChunks : List (List Nat)}
    {mem : List Nat → Bool} {bs : List Nat} {b : Nat} {wt : Nat × List Nat}
    (hlen : permCount = perms.length)
    (hfastperm : ∀ i, i < perms.length → permFastAt permChunks i = perms.getD i 0)
    (h : attemptOKFast core candL permCount permChunks mem bs b wt = true) :
    attemptOK core candL perms mem bs b wt = true := by
  unfold attemptOKFast at h
  unfold attemptOK
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨hp, hm⟩, hset⟩ := h
  have hpL : wt.1 < perms.length := by rwa [hlen] at hp
  refine ⟨⟨hpL, hm⟩, ?_⟩
  rw [hfastperm wt.1 hpL] at hset
  exact hset

theorem checkNodeTargetFast_sound {target : Nat} {core candL perms : List Nat} {permCount : Nat} {permChunks : List (List Nat)}
    {mem : List Nat → Bool} {bs ext : List Nat} {cst : Nat}
    (hlen : permCount = perms.length)
    (hfastperm : ∀ i, i < perms.length → permFastAt permChunks i = perms.getD i 0) :
    ∀ (cs : List (Nat × Nat)) (ws : List (Nat × List Nat)),
      checkNodeTargetFast target core candL permCount permChunks mem bs ext cst cs ws = true →
      checkNodeTarget target core candL perms mem bs ext cst cs ws = true := by
  intro cs
  induction cs with
  | nil =>
    intro ws h
    rfl
  | cons bc cs ih =>
    intro ws h
    unfold checkNodeTargetFast at h
    unfold checkNodeTarget
    by_cases hl : quickLegal ext cst bc = true
    · rw [if_pos hl] at h
      rw [if_pos hl]
      by_cases hv : quickViable target bs cst bc = true
      · rw [if_pos hv] at h
        rw [if_pos hv]
        cases ws with
        | nil => exact absurd h (by simp)
        | cons w ws' =>
          simp only [Bool.and_eq_true] at h
          rw [Bool.and_eq_true]
          exact ⟨attemptOKFast_sound hlen hfastperm h.1, ih ws' h.2⟩
      · rw [if_neg hv] at h
        rw [if_neg hv]
        exact ih ws h
    · rw [if_neg hl] at h
      rw [if_neg hl]
      exact ih ws h

theorem satOKTargetFast_sound {target : Nat} {core candL : List Nat} {candC : List (Nat × Nat)}
    {perms : List Nat} {permCount : Nat} {permChunks : List (List Nat)} {mem : List Nat → Bool}
    {nodes : List (List Nat × List (Nat × List Nat))}
    (hlen : permCount = perms.length)
    (hfastperm : ∀ i, i < perms.length → permFastAt permChunks i = perms.getD i 0)
    (h : satOKTargetFast target core candL candC permCount permChunks mem nodes = true) :
    satOKTarget target core candL candC perms mem nodes = true := by
  unfold satOKTargetFast at h
  unfold satOKTarget
  rw [List.all_eq_true] at h ⊢
  intro nw hnw
  have hn := h nw hnw
  simp only [Bool.and_eq_true] at hn ⊢
  exact ⟨hn.1, checkNodeTargetFast_sound hlen hfastperm _ _ hn.2⟩

#print axioms E19FastSatTarget.attemptOKFast_sound
#print axioms E19FastSatTarget.checkNodeTargetFast_sound
#print axioms E19FastSatTarget.satOKTargetFast_sound

end E19FastSatTarget
