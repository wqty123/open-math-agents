import BitplaneCount9
import BitplanePlaneInput

/-!
Lane-level semantic reflection for nine-bit bitplane population counts.
-/

namespace BitplaneCount9Bridge

open BitplaneCount9 BitplanePlaneInput BitplaneCompare4 BitplaneCount4

/-- Equality of the bitplanes of two nine-bit vectors. -/
def vec9EqPlane (full : Nat) (v w : Vec9) : Nat :=
  foldAnd full [
    eqPlane full v.b0 w.b0, eqPlane full v.b1 w.b1, eqPlane full v.b2 w.b2,
    eqPlane full v.b3 w.b3, eqPlane full v.b4 w.b4, eqPlane full v.b5 w.b5,
    eqPlane full v.b6 w.b6, eqPlane full v.b7 w.b7, eqPlane full v.b8 w.b8]

theorem val9_eq_of_laneBit_vec9EqPlane {width lane : Nat} (hl : lane < width)
    {v w : Vec9}
    (h : laneBit (vec9EqPlane (fullMask width) v w) lane = true) :
    val9 v lane = val9 w lane := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  rw [vec9EqPlane, laneBit_foldAnd _ hf, List.all_eq_true] at h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, false_or, forall_eq_or_imp,
    forall_eq] at h
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
  rw [laneBit_eqPlane hf] at h0
  rw [laneBit_eqPlane hf] at h1
  rw [laneBit_eqPlane hf] at h2
  rw [laneBit_eqPlane hf] at h3
  rw [laneBit_eqPlane hf] at h4
  rw [laneBit_eqPlane hf] at h5
  rw [laneBit_eqPlane hf] at h6
  rw [laneBit_eqPlane hf] at h7
  rw [laneBit_eqPlane hf] at h8
  have e0 : laneBit v.b0 lane = laneBit w.b0 lane := beq_iff_eq.mp h0
  have e1 : laneBit v.b1 lane = laneBit w.b1 lane := beq_iff_eq.mp h1
  have e2 : laneBit v.b2 lane = laneBit w.b2 lane := beq_iff_eq.mp h2
  have e3 : laneBit v.b3 lane = laneBit w.b3 lane := beq_iff_eq.mp h3
  have e4 : laneBit v.b4 lane = laneBit w.b4 lane := beq_iff_eq.mp h4
  have e5 : laneBit v.b5 lane = laneBit w.b5 lane := beq_iff_eq.mp h5
  have e6 : laneBit v.b6 lane = laneBit w.b6 lane := beq_iff_eq.mp h6
  have e7 : laneBit v.b7 lane = laneBit w.b7 lane := beq_iff_eq.mp h7
  have e8 : laneBit v.b8 lane = laneBit w.b8 lane := beq_iff_eq.mp h8
  simp [val9, e0, e1, e2, e3, e4, e5, e6, e7, e8]

theorem boolSum_eq_filter_length {α : Type} (cs : List α) (pass : α → Bool) :
    ((cs.map pass).map bval).sum = (cs.filter pass).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
      rw [List.map_map] at ih
      cases hc : pass c
      · simp [List.filter, hc, bval]
        exact ih
      · simp [List.filter, hc, bval]
        rw [ih]
        omega

theorem countVal_eq_filter_length_of_laneBits {α : Type}
    (bits : List Nat) (cs : List α) (pass : α → Bool) (lane : Nat)
    (hbits : bits.map (fun b => laneBit b lane) = cs.map pass) :
    countVal bits lane = (cs.filter pass).length := by
  unfold countVal
  change (bits.map (bval ∘ fun b => laneBit b lane)).sum = _
  rw [← List.map_map]
  rw [hbits]
  exact boolSum_eq_filter_length cs pass

/-- Main count-alignment reflection: candidate pass planes counted by `count9` agree
with an externally supplied nine-bit witness-count vector. -/
theorem filter_length_eq_witnessCount_of_vec9Eq
    {α : Type} {width lane : Nat} (hl : lane < width)
    (bits : List Nat) (cs : List α) (pass : α → Bool) (w : Vec9)
    (hbits : bits.map (fun b => laneBit b lane) = cs.map pass)
    (hlen : bits.length ≤ 511)
    (heq : laneBit (vec9EqPlane (fullMask width) (count9 bits) w) lane = true) :
    (cs.filter pass).length = val9 w lane := by
  rw [← countVal_eq_filter_length_of_laneBits bits cs pass lane hbits]
  rw [← count9_correct_of_length_le_511 bits lane hlen]
  exact val9_eq_of_laneBit_vec9EqPlane hl heq

#print axioms BitplaneCount9Bridge.filter_length_eq_witnessCount_of_vec9Eq

end BitplaneCount9Bridge
