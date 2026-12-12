import E19m.LowcliqueForwardFast2

/-!
Soundness bridge for the fast bitmask permutation validator.

`permMaskOK` is the kernel-cheap 13-step accumulator used by packed transition scan;
`permOK` is the pairwise list validator already tied to the semantic equivalence proof.
Only the sound direction is needed for certificates.
-/

open E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2

namespace E19LowcliquePermMaskReflection

def pfast (w x : Nat) : Nat := (w >>> (5*x)) &&& 31

theorem pfast_eq_pos (w x : Nat) : pfast w x = pos w x := by
  change (w >>> (5*x)) &&& (2^5 - 1) = (w >>> (5*x)) % (2^5)
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- Invariant of the fast permutation scan after processing vertex positions `< start`. -/
def PermInv (w start seen : Nat) : Prop :=
  (∀ p, seen.testBit p = true ↔ ∃ x < start, pfast w x = p) ∧
    (∀ x < start, pfast w x < 13) ∧
    (∀ x y, x < start → y < start → pfast w x = pfast w y → x = y)

theorem permInv_zero (w : Nat) : PermInv w 0 0 := by
  constructor
  · intro p
    simp [Nat.testBit_zero]
  constructor
  · intro x hx
    omega
  · intro x y hx hy h
    omega

theorem permInv_step {w start seen : Nat} (hinv : PermInv w start seen)
    {p : Nat} (hp : p = pfast w start)
    (hp13 : p < 13) (hnew : ¬ seen.testBit p = true) :
    PermInv w (start+1) (seen ||| (1 <<< p)) := by
  rcases hinv with ⟨hseen, hbnd, hinj⟩
  constructor
  · intro q
    rw [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · intro hq
      rcases hq with hq | hqold
      · rcases (hseen q).mp hq with ⟨x,hx,hpx⟩
        exact ⟨x, by omega, hpx⟩
      · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at hqold
        have hqp : q = p := (of_decide_eq_true hqold).symm
        refine ⟨start, by omega, ?_⟩
        rw [hqp, ← hp]
    · intro hq
      rcases hq with ⟨x,hx,hpx⟩
      by_cases hxs : x = start
      · subst x
        right
        rw [← hpx, ← hp, Nat.one_shiftLeft, Nat.testBit_two_pow]
        simp
      · left
        apply (hseen q).mpr
        exact ⟨x, by omega, hpx⟩
  constructor
  · intro x hx
    by_cases hxs : x = start
    · subst x
      rw [← hp]
      exact hp13
    · exact hbnd x (by omega)
  · intro x y hx hy hxy
    by_cases hxs : x = start
    · subst x
      by_cases hys : y = start
      · omega
      · have hyold : y < start := by omega
        have hpyseen : seen.testBit (pfast w y) = true := by
          apply (hseen (pfast w y)).mpr
          exact ⟨y, hyold, rfl⟩
        have hpnew : pfast w start ≠ pfast w y := by
          intro hEq
          have : seen.testBit (pfast w start) = true := by
            rw [hEq]
            exact hpyseen
          rw [hp] at hnew
          exact hnew this
        exact False.elim (hpnew hxy)
    · have hxold : x < start := by omega
      by_cases hys : y = start
      · subst y
        have hpxseen : seen.testBit (pfast w x) = true := by
          apply (hseen (pfast w x)).mpr
          exact ⟨x, hxold, rfl⟩
        have hpnew : pfast w x ≠ pfast w start := by
          intro hEq
          have : seen.testBit (pfast w start) = true := by
            rw [← hEq]
            exact hpxseen
          rw [hp] at hnew
          exact hnew this
        exact False.elim (hpnew hxy)
      · exact hinj x y hxold (by omega) hxy

/-- Forward invariant preservation of the recursive bitmask scan. -/
theorem permMaskStep_invariant : ∀ fuel start seen,
    start + fuel = 13 → PermInv w start seen →
    permMaskStep w fuel seen = true → ∃ seen', PermInv w 13 seen' 
  | 0, start, seen, hsum, hinv, hres => by
      have hstart : start = 13 := by omega
      exact ⟨seen, by simpa [hstart] using hinv⟩
  | fuel+1, start, seen, hsum, hinv, hres => by
      simp only [permMaskStep] at hres
      have hx : 13 - (fuel + 1) = start := by omega
      rw [hx] at hres
      let p := pfast w start
      have hpdef : p = (w >>> (5*start)) &&& 31 := rfl
      rw [← hpdef] at hres
      by_cases hpok : p < 13 && !(seen.testBit p)
      · rw [if_pos hpok] at hres
        have hparts := Bool.and_eq_true_iff.mp hpok
        have hp13 : p < 13 := of_decide_eq_true hparts.1
        have hnot : ¬ seen.testBit p = true := by
          cases ht : seen.testBit p <;> simp [ht] at hparts ⊢
        have hstep := permInv_step hinv rfl hp13 hnot
        have hsum' : start + 1 + fuel = 13 := by omega
        exact permMaskStep_invariant fuel (start+1) (seen ||| (1 <<< p)) hsum' hstep hres
      · rw [if_neg hpok] at hres
        simp at hres

theorem permMaskOK_positions_sound {w : Nat} (h : permMaskOK w = true) :
    (∀ x < 13, pos w x < 13) ∧
      ∀ x y, x < 13 → y < 13 → pos w x = pos w y → x = y := by
  unfold permMaskOK at h
  obtain ⟨seen', hinv⟩ := permMaskStep_invariant (w := w) 13 0 0 (by omega) (permInv_zero w) h
  rcases hinv with ⟨hseen, hbnd, hinj⟩
  constructor
  · intro x hx
    have := hbnd x hx
    rwa [pfast_eq_pos] at this
  · intro x y hx hy hxy
    apply hinj x y hx hy
    rw [pfast_eq_pos, pfast_eq_pos]
    exact hxy

theorem permMaskOK_sound {w : Nat} (h : permMaskOK w = true) : permOK 13 w = true := by
  rcases permMaskOK_positions_sound h with ⟨hbnd, hinj⟩
  simp only [permOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  intro i hi
  constructor
  · exact hbnd i hi
  · intro j hj
    by_cases hij : i = j
    · subst j
      simp
    · have hne : pos w i ≠ pos w j := by
        intro hpq
        exact hij (hinj i j hi hj hpq)
      simp [hij, hne]


/-- Bitwise-position variant of `applyPosGo`: identical recursion, but positions are
extracted with `&&& 31` instead of division/modulo. -/
def applyPosFastGo (w b : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | i :: is, acc => applyPosFastGo w b is (if b.testBit i then acc ||| (1 <<< pfast w i) else acc)

def applyMaskPosFast (n w b : Nat) : Nat := applyPosFastGo w b (List.range n) 0

theorem applyPosFastGo_eq_applyPosGo (w b : Nat) :
    ∀ is acc, applyPosFastGo w b is acc = applyPosGo w b is acc
  | [], acc => rfl
  | i :: is, acc => by
      simp [applyPosFastGo, applyPosGo, pfast_eq_pos,
        applyPosFastGo_eq_applyPosGo w b is]

theorem applyMaskPosFast_eq (n w b : Nat) :
    applyMaskPosFast n w b = applyMaskPos n w b := by
  simp [applyMaskPosFast, applyMaskPos, applyPosFastGo_eq_applyPosGo]


#print axioms applyMaskPosFast_eq

#print axioms permMaskOK_sound

end E19LowcliquePermMaskReflection
