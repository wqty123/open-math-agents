import BitplaneCount4

namespace BitplaneCount9

open BitplaneCount4

structure Vec9 where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat
  b6 : Nat
  b7 : Nat
  b8 : Nat

def val9 (v : Vec9) (lane : Nat) : Nat :=
  bval (laneBit v.b0 lane) + 2*bval (laneBit v.b1 lane) +
    4*bval (laneBit v.b2 lane) + 8*bval (laneBit v.b3 lane) +
    16*bval (laneBit v.b4 lane) + 32*bval (laneBit v.b5 lane) +
    64*bval (laneBit v.b6 lane) + 128*bval (laneBit v.b7 lane) +
    256*bval (laneBit v.b8 lane)

def zero9 : Vec9 := ⟨0,0,0,0,0,0,0,0,0⟩

def inc9 (v : Vec9) (b : Nat) : Vec9 :=
  let c0 := v.b0 &&& b
  let s0 := v.b0 ^^^ b
  let c1 := v.b1 &&& c0
  let s1 := v.b1 ^^^ c0
  let c2 := v.b2 &&& c1
  let s2 := v.b2 ^^^ c1
  let c3 := v.b3 &&& c2
  let s3 := v.b3 ^^^ c2
  let c4 := v.b4 &&& c3
  let s4 := v.b4 ^^^ c3
  let c5 := v.b5 &&& c4
  let s5 := v.b5 ^^^ c4
  let c6 := v.b6 &&& c5
  let s6 := v.b6 ^^^ c5
  let c7 := v.b7 &&& c6
  let s7 := v.b7 ^^^ c6
  let _c8 := v.b8 &&& c7
  let s8 := v.b8 ^^^ c7
  ⟨s0,s1,s2,s3,s4,s5,s6,s7,s8⟩

theorem inc9_correct (v : Vec9) (b lane : Nat) :
    val9 (inc9 v b) lane = (val9 v lane + bval (laneBit b lane)) % 512 := by
  simp [inc9, val9, laneBit_land, laneBit_xor]
  cases h0 : laneBit v.b0 lane <;>
  cases h1 : laneBit v.b1 lane <;>
  cases h2 : laneBit v.b2 lane <;>
  cases h3 : laneBit v.b3 lane <;>
  cases h4 : laneBit v.b4 lane <;>
  cases h5 : laneBit v.b5 lane <;>
  cases h6 : laneBit v.b6 lane <;>
  cases h7 : laneBit v.b7 lane <;>
  cases h8 : laneBit v.b8 lane <;>
  cases hb : laneBit b lane <;> simp [bval]

def count9 : List Nat → Vec9
  | [] => zero9
  | b :: bs => inc9 (count9 bs) b

theorem val9_zero9 (lane : Nat) : val9 zero9 lane = 0 := by
  simp [val9, zero9, laneBit, bval]

theorem count9_mod_correct (bits : List Nat) (lane : Nat) :
    val9 (count9 bits) lane = countVal bits lane % 512 := by
  induction bits with
  | nil =>
      simp [count9, countVal, val9_zero9]
  | cons b bs ih =>
      simp [count9, countVal, List.map_cons, List.sum_cons]
      rw [inc9_correct, ih]
      (cases hb : laneBit b lane <;> simp [bval, countVal]); omega

theorem count9_correct_of_le (bits : List Nat) (lane : Nat)
    (h : countVal bits lane ≤ 511) :
    val9 (count9 bits) lane = countVal bits lane := by
  rw [count9_mod_correct]
  exact Nat.mod_eq_of_lt (by omega)

theorem count9_correct_of_length_le_511 (bits : List Nat) (lane : Nat)
    (h : bits.length ≤ 511) :
    val9 (count9 bits) lane = countVal bits lane := by
  apply count9_correct_of_le
  have hb := countVal_le_length bits lane
  omega

#print axioms count9_mod_correct
#print axioms count9_correct_of_le
#print axioms count9_correct_of_length_le_511

end BitplaneCount9
