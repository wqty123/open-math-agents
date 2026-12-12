import BitplaneCompare4
import Mathlib.Tactic.IntervalCases

namespace BitplaneMod13

open BitplaneCount4 BitplaneCompare4

structure Vec5 where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat

def val5 (v : Vec5) (lane : Nat) : Nat :=
  bval (laneBit v.b0 lane) + 2*bval (laneBit v.b1 lane) +
    4*bval (laneBit v.b2 lane) + 8*bval (laneBit v.b3 lane) +
    16*bval (laneBit v.b4 lane)

def add4Carry (a b : Vec4) : Vec5 :=
  let s0 := a.b0 ^^^ b.b0
  let c1 := a.b0 &&& b.b0
  let x1 := a.b1 ^^^ b.b1
  let s1 := x1 ^^^ c1
  let c2 := (a.b1 &&& b.b1) ||| (x1 &&& c1)
  let x2 := a.b2 ^^^ b.b2
  let s2 := x2 ^^^ c2
  let c3 := (a.b2 &&& b.b2) ||| (x2 &&& c2)
  let x3 := a.b3 ^^^ b.b3
  let s3 := x3 ^^^ c3
  let c4 := (a.b3 &&& b.b3) ||| (x3 &&& c3)
  ⟨s0,s1,s2,s3,c4⟩

theorem val5_add4Carry (a b : Vec4) (lane : Nat) :
    val5 (add4Carry a b) lane = val4 a lane + val4 b lane := by
  simp [add4Carry, val5, val4, laneBit_land, laneBit_lor, laneBit_xor, bval]
  cases a0 : laneBit a.b0 lane <;>
  cases a1 : laneBit a.b1 lane <;>
  cases a2 : laneBit a.b2 lane <;>
  cases a3 : laneBit a.b3 lane <;>
  cases b0 : laneBit b.b0 lane <;>
  cases b1 : laneBit b.b1 lane <;>
  cases b2 : laneBit b.b2 lane <;>
  cases b3 : laneBit b.b3 lane <;> simp

def low4Of5 (v : Vec5) : Vec4 := ⟨v.b0,v.b1,v.b2,v.b3⟩

def constVec4 (width n : Nat) : Vec4 :=
  ⟨if n.testBit 0 then fullMask width else 0,
   if n.testBit 1 then fullMask width else 0,
   if n.testBit 2 then fullMask width else 0,
   if n.testBit 3 then fullMask width else 0⟩


theorem laneBit_constSelector {width lane : Nat} (hl : lane < width) (n b : Nat) :
    laneBit (if n.testBit b then fullMask width else 0) lane = n.testBit b := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  cases hb : n.testBit b
  · simp [hb, laneBit]
  · simp [hb, hf]

theorem laneBit_zero_bit (lane : Nat) : laneBit 0 lane = false := by
  simp [laneBit]


theorem val4_constVec4 {width lane n : Nat} (hl : lane < width) (hn : n < 16) :
    val4 (constVec4 width n) lane = n := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  interval_cases n <;> simp [constVec4, val4, laneBit_constSelector hl, hf, laneBit_zero_bit, bval] <;> decide

def select4 (full sel : Nat) (a b : Vec4) : Vec4 :=
  ⟨(sel &&& a.b0) ||| (bn full sel &&& b.b0),
   (sel &&& a.b1) ||| (bn full sel &&& b.b1),
   (sel &&& a.b2) ||| (bn full sel &&& b.b2),
   (sel &&& a.b3) ||| (bn full sel &&& b.b3)⟩

theorem val4_select4 {width lane : Nat} (hl : lane < width)
    (sel : Nat) (a b : Vec4) :
    val4 (select4 (fullMask width) sel a b) lane =
      (if laneBit sel lane then val4 a lane else val4 b lane) := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  cases hs : laneBit sel lane <;>
    simp [select4, val4, laneBit_land, laneBit_lor, laneBit_bn hf, hs, bval]

def mod13AddVec (width : Nat) (a b : Vec4) : Vec4 :=
  let sum := add4Carry a b
  let low := low4Of5 sum
  let twelve := constVec4 width 12
  let ge := sum.b4 ||| gt4 (fullMask width) low twelve
  let plus3 := inc4 (inc4 (inc4 low (fullMask width)) (fullMask width)) (fullMask width)
  select4 (fullMask width) ge plus3 low

theorem val4_mod13AddVec {width lane : Nat} (hl : lane < width)
    (a b : Vec4) (ha : val4 a lane < 13) (hb : val4 b lane < 13) :
    val4 (mod13AddVec width a b) lane = (val4 a lane + val4 b lane) % 13 := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  let sum := add4Carry a b
  have hsum5 : val5 sum lane = val4 a lane + val4 b lane := val5_add4Carry a b lane
  have hsumlt : val4 a lane + val4 b lane < 26 := by omega
  have hsplit : val4 (low4Of5 sum) lane + 16 * bval (laneBit sum.b4 lane) =
      val4 a lane + val4 b lane := by
    have h := hsum5
    simp [val5, val4, low4Of5] at h
    exact h
  have hlow16 : val4 (low4Of5 sum) lane < 16 := by
    simp [val4]
    cases x0 : laneBit (low4Of5 sum).b0 lane <;>
    cases x1 : laneBit (low4Of5 sum).b1 lane <;>
    cases x2 : laneBit (low4Of5 sum).b2 lane <;>
    cases x3 : laneBit (low4Of5 sum).b3 lane <;> simp [bval]
  have hgt : laneBit (gt4 (fullMask width) (low4Of5 sum) (constVec4 width 12)) lane =
      decide (val4 (low4Of5 sum) lane > 12) := by
    rw [gt4_correct hl, val4_constVec4 hl (by decide : 12 < 16)]
  have hge : laneBit (sum.b4 ||| gt4 (fullMask width) (low4Of5 sum) (constVec4 width 12)) lane =
      (laneBit sum.b4 lane || decide (val4 (low4Of5 sum) lane > 12)) := by
    rw [laneBit_lor, hgt]
  unfold mod13AddVec
  rw [val4_select4 hl]
  rw [hge]
  have hinc1 : val4 (inc4 (low4Of5 sum) (fullMask width)) lane =
      (val4 (low4Of5 sum) lane + 1) % 16 := by
    rw [inc4_correct]
    simp [hf, bval]
  have hinc2 : val4 (inc4 (inc4 (low4Of5 sum) (fullMask width)) (fullMask width)) lane =
      (val4 (low4Of5 sum) lane + 2) % 16 := by
    rw [inc4_correct, hinc1]
    simp [hf, bval]
  have hinc3 : val4 (inc4 (inc4 (inc4 (low4Of5 sum) (fullMask width)) (fullMask width)) (fullMask width)) lane =
      (val4 (low4Of5 sum) lane + 3) % 16 := by
    rw [inc4_correct, hinc2]
    simp [hf, bval]
  rw [hinc3]
  by_cases hc : laneBit sum.b4 lane = true
  · simp [hc]
    have hx : val4 a lane + val4 b lane = val4 (low4Of5 sum) lane + 16 := by
      have hbv : bval (laneBit sum.b4 lane) = 1 := by simp [hc, bval]
      omega
    have hlowlt : val4 (low4Of5 sum) lane < 10 := by omega
    have hmod : (val4 (low4Of5 sum) lane + 3) % 16 = val4 (low4Of5 sum) lane + 3 := by
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega
  · have hcf : laneBit sum.b4 lane = false := by
      cases hcb : laneBit sum.b4 lane
      · rfl
      · exact False.elim (hc hcb)
    simp [hcf]
    have hx : val4 a lane + val4 b lane = val4 (low4Of5 sum) lane := by
      have hbv : bval (laneBit sum.b4 lane) = 0 := by simp [hcf, bval]
      omega
    by_cases hg : val4 (low4Of5 sum) lane > 12
    · simp [hg]
      have hlowrange : 13 ≤ val4 (low4Of5 sum) lane ∧ val4 (low4Of5 sum) lane < 16 := by omega
      have hmod : (val4 (low4Of5 sum) lane + 3) % 16 = val4 (low4Of5 sum) lane - 13 := by
        omega
      rw [hmod]
      omega
    · simp [hg]
      have hlt : val4 (low4Of5 sum) lane < 13 := by omega
      rw [hx]
      exact (Nat.mod_eq_of_lt hlt).symm

#print axioms val5_add4Carry
#print axioms val4_mod13AddVec

end BitplaneMod13
