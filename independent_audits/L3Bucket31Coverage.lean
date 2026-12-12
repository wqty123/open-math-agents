import L3EndpointAssembly
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

namespace L3Bucket31Coverage

open Finset
open BiglineFamilyBasic
open L3EndpointAssembly
open E19Atomic E19AtomicMask

abbrev Fam13 := Finset (Finset (Fin 13))

def incidenceAt (F : Fam13) (v : Fin 13) : Nat :=
  (F.filter fun a => v ∈ a).card

def vertexWeight (v : Fin 13) : Nat := 2 ^ v.val

theorem incidenceAt_weighted_eq_sum (F : Fam13) (v : Fin 13) :
    incidenceAt F v * vertexWeight v =
      ∑ a ∈ F, if v ∈ a then vertexWeight v else 0 := by
  unfold incidenceAt
  rw [Finset.card_filter]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : v ∈ a <;> simp [h]

theorem line_weight_eq_indicator_sum (a : Finset (Fin 13)) :
    (∑ v ∈ a, vertexWeight v) = ∑ v : Fin 13, if v ∈ a then vertexWeight v else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp



theorem incidenceAt_eq_sum_indicator (F : Fam13) (v : Fin 13) :
    incidenceAt F v = ∑ a ∈ F, (if v ∈ a then 1 else 0) := by
  unfold incidenceAt
  rw [Finset.card_filter]

theorem line_card_eq_indicator_sum (a : Finset (Fin 13)) :
    a.card = ∑ v : Fin 13, (if v ∈ a then 1 else 0) := by
  rw [← Finset.card_filter]
  congr 1
  ext v
  simp

theorem incidence_sum_eq_line_card_sum (F : Fam13) :
    (∑ v : Fin 13, incidenceAt F v) = ∑ a ∈ F, a.card := by
  calc
    (∑ v : Fin 13, incidenceAt F v)
        = ∑ v : Fin 13, ∑ a ∈ F, (if v ∈ a then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro v hv
          exact incidenceAt_eq_sum_indicator F v
    _ = ∑ a ∈ F, ∑ v : Fin 13, (if v ∈ a then 1 else 0) := by
          exact Finset.sum_comm
    _ = ∑ a ∈ F, a.card := by
          apply Finset.sum_congr rfl
          intro a ha
          exact (line_card_eq_indicator_sum a).symm

theorem incidence_sum_eq_low_of_high_zero (F : Fam13)
    (hhigh : ∀ v : Fin 13, 5 ≤ v.val → incidenceAt F v = 0) :
    (∑ v : Fin 13, incidenceAt F v) =
      incidenceAt F ⟨0, by norm_num⟩ + incidenceAt F ⟨1, by norm_num⟩ +
        incidenceAt F ⟨2, by norm_num⟩ + incidenceAt F ⟨3, by norm_num⟩ +
        incidenceAt F ⟨4, by norm_num⟩ := by
  rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]
  have h5 := hhigh ⟨5, by norm_num⟩ (by norm_num)
  have h6 := hhigh ⟨6, by norm_num⟩ (by norm_num)
  have h7 := hhigh ⟨7, by norm_num⟩ (by norm_num)
  have h8 := hhigh ⟨8, by norm_num⟩ (by norm_num)
  have h9 := hhigh ⟨9, by norm_num⟩ (by norm_num)
  have h10 := hhigh ⟨10, by norm_num⟩ (by norm_num)
  have h11 := hhigh ⟨11, by norm_num⟩ (by norm_num)
  have h12 := hhigh ⟨12, by norm_num⟩ (by norm_num)
  rw [h5,h6,h7,h8,h9,h10,h11,h12]
  simp

theorem line_card_sum_bounds (F : Fam13) (hsize : SizeRange F) :
    3 * F.card ≤ (∑ a ∈ F, a.card) ∧ (∑ a ∈ F, a.card) ≤ 5 * F.card := by
  constructor
  · calc
      3 * F.card = ∑ a ∈ F, 3 := by simp; omega
      _ ≤ ∑ a ∈ F, a.card := by
        apply Finset.sum_le_sum
        intro a ha
        exact (hsize a ha).1
  · calc
      (∑ a ∈ F, a.card) ≤ ∑ a ∈ F, 5 := by
        apply Finset.sum_le_sum
        intro a ha
        exact (hsize a ha).2
      _ = 5 * F.card := by simp; omega

theorem incidence_le_card (F : Fam13) (v : Fin 13) :
    incidenceAt F v ≤ F.card := by
  unfold incidenceAt
  exact Finset.card_filter_le F fun a => v ∈ a


theorem incidence_arithmetic_cases (m0 m1 m2 m3 m4 n : Nat)
    (hw : m0 + 2*m1 + 4*m2 + 8*m3 + 16*m4 = 31)
    (h0 : m0 ≤ n) (h1 : m1 ≤ n) (h2 : m2 ≤ n) (h3 : m3 ≤ n) (h4 : m4 ≤ n)
    (hn : 1 ≤ n) (b0 : m0 ≤ 31) (b1 : m1 ≤ 15) (b2 : m2 ≤ 7)
    (b3 : m3 ≤ 3) (b4 : m4 ≤ 1)
    (hlo : 3*n ≤ m0+m1+m2+m3+m4)
    (hhi : m0+m1+m2+m3+m4 ≤ 5*n) :
    (m0=1 ∧ m1=1 ∧ m2=1 ∧ m3=1 ∧ m4=1 ∧ n=1) ∨
    (m0=3 ∧ m1=2 ∧ m2=2 ∧ m3=2 ∧ m4=0 ∧ n=3) := by
  interval_cases m4 <;> interval_cases m3 <;> interval_cases m2 <;> omega

theorem incidence_eq_zero_of_weighted31 {F : Fam13} {v : Fin 13}
    (hsum : (∑ v : Fin 13, incidenceAt F v * vertexWeight v) = 31)
    (hv : 5 ≤ v.val) :
    incidenceAt F v = 0 := by
  by_contra hz
  have hpos : 0 < incidenceAt F v := Nat.pos_of_ne_zero hz
  have htermle : incidenceAt F v * vertexWeight v ≤
      ∑ v : Fin 13, incidenceAt F v * vertexWeight v := by
    exact Finset.single_le_sum (f := fun i => incidenceAt F i * vertexWeight i) (fun i hi => Nat.zero_le _) (Finset.mem_univ v)
  have hpow : 32 ≤ vertexWeight v := by
    unfold vertexWeight
    have hp := Nat.pow_le_pow_right (by omega : 0 < 2) hv
    norm_num at hp
    exact hp
  have hterm : 32 ≤ incidenceAt F v * vertexWeight v := by
    calc
      32 ≤ vertexWeight v := hpow
      _ = 1 * vertexWeight v := by omega
      _ ≤ incidenceAt F v * vertexWeight v := Nat.mul_le_mul_right _ hpos
  omega

theorem weighted_sum_eq_low_of_high_zero (F : Fam13)
    (hhigh : ∀ v : Fin 13, 5 ≤ v.val → incidenceAt F v = 0) :
    (∑ v : Fin 13, incidenceAt F v * vertexWeight v) =
      incidenceAt F ⟨0, by norm_num⟩ + 2 * incidenceAt F ⟨1, by norm_num⟩ +
        4 * incidenceAt F ⟨2, by norm_num⟩ + 8 * incidenceAt F ⟨3, by norm_num⟩ +
        16 * incidenceAt F ⟨4, by norm_num⟩ := by
  rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ, vertexWeight]
  have h5 := hhigh ⟨5, by norm_num⟩ (by norm_num)
  have h6 := hhigh ⟨6, by norm_num⟩ (by norm_num)
  have h7 := hhigh ⟨7, by norm_num⟩ (by norm_num)
  have h8 := hhigh ⟨8, by norm_num⟩ (by norm_num)
  have h9 := hhigh ⟨9, by norm_num⟩ (by norm_num)
  have h10 := hhigh ⟨10, by norm_num⟩ (by norm_num)
  have h11 := hhigh ⟨11, by norm_num⟩ (by norm_num)
  have h12 := hhigh ⟨12, by norm_num⟩ (by norm_num)
  rw [h5,h6,h7,h8,h9,h10,h11,h12]
  omega

theorem weighted_incidence_sum_eq_bucketCode (F : Fam13) :
    (∑ v : Fin 13, incidenceAt F v * vertexWeight v) = bucketCode F := by
  calc
    (∑ v : Fin 13, incidenceAt F v * vertexWeight v)
        = ∑ v : Fin 13, ∑ a ∈ F, if v ∈ a then vertexWeight v else 0 := by
          apply Finset.sum_congr rfl
          intro v hv
          exact incidenceAt_weighted_eq_sum F v
    _ = ∑ a ∈ F, ∑ v : Fin 13, if v ∈ a then vertexWeight v else 0 := by
          exact Finset.sum_comm
    _ = bucketCode F := by
          unfold bucketCode
          apply Finset.sum_congr rfl
          intro a ha
          exact (line_weight_eq_indicator_sum a).symm

theorem incidence_profile_classification (F : Fam13)
    (hsize : SizeRange F) (hbucket : bucketCode F = 31) :
    let m0 := incidenceAt F ⟨0, by norm_num⟩
    let m1 := incidenceAt F ⟨1, by norm_num⟩
    let m2 := incidenceAt F ⟨2, by norm_num⟩
    let m3 := incidenceAt F ⟨3, by norm_num⟩
    let m4 := incidenceAt F ⟨4, by norm_num⟩
    (m0=1 ∧ m1=1 ∧ m2=1 ∧ m3=1 ∧ m4=1 ∧ F.card=1) ∨
    (m0=3 ∧ m1=2 ∧ m2=2 ∧ m3=2 ∧ m4=0 ∧ F.card=3) := by
  let m0 := incidenceAt F ⟨0, by norm_num⟩
  let m1 := incidenceAt F ⟨1, by norm_num⟩
  let m2 := incidenceAt F ⟨2, by norm_num⟩
  let m3 := incidenceAt F ⟨3, by norm_num⟩
  let m4 := incidenceAt F ⟨4, by norm_num⟩
  have hwsum : (∑ v : Fin 13, incidenceAt F v * vertexWeight v) = 31 := by
    rw [weighted_incidence_sum_eq_bucketCode F]
    exact hbucket
  have hhigh : ∀ v : Fin 13, 5 ≤ v.val → incidenceAt F v = 0 := by
    intro v hv
    exact incidence_eq_zero_of_weighted31 hwsum hv
  have hw : m0 + 2*m1 + 4*m2 + 8*m3 + 16*m4 = 31 := by
    have h := weighted_sum_eq_low_of_high_zero F hhigh
    rw [hwsum] at h
    simpa [m0,m1,m2,m3,m4] using h.symm
  have hsuminc : (∑ v : Fin 13, incidenceAt F v) = ∑ a ∈ F, a.card :=
    incidence_sum_eq_line_card_sum F
  have hlowsum : m0+m1+m2+m3+m4 = ∑ a ∈ F, a.card := by
    have h := incidence_sum_eq_low_of_high_zero F hhigh
    rw [hsuminc] at h
    simpa [m0,m1,m2,m3,m4] using h.symm
  have hbounds := line_card_sum_bounds F hsize
  have hlo : 3*F.card ≤ m0+m1+m2+m3+m4 := by
    rw [hlowsum]
    exact hbounds.1
  have hhi : m0+m1+m2+m3+m4 ≤ 5*F.card := by
    rw [hlowsum]
    exact hbounds.2
  have hn : 1 ≤ F.card := by
    by_contra hz
    have hc0 : F.card = 0 := by omega
    have hF : F = ∅ := Finset.card_eq_zero.mp hc0
    have hb0 : bucketCode F = 0 := by simp [hF, bucketCode]
    omega
  have h0 : m0 ≤ F.card := by simpa [m0] using incidence_le_card F ⟨0, by norm_num⟩
  have h1 : m1 ≤ F.card := by simpa [m1] using incidence_le_card F ⟨1, by norm_num⟩
  have h2 : m2 ≤ F.card := by simpa [m2] using incidence_le_card F ⟨2, by norm_num⟩
  have h3 : m3 ≤ F.card := by simpa [m3] using incidence_le_card F ⟨3, by norm_num⟩
  have h4 : m4 ≤ F.card := by simpa [m4] using incidence_le_card F ⟨4, by norm_num⟩
  have b0 : m0 ≤ 31 := by omega
  have b1 : m1 ≤ 15 := by omega
  have b2 : m2 ≤ 7 := by omega
  have b3 : m3 ≤ 3 := by omega
  have b4 : m4 ≤ 1 := by omega
  exact incidence_arithmetic_cases m0 m1 m2 m3 m4 F.card hw h0 h1 h2 h3 h4 hn b0 b1 b2 b3 b4 hlo hhi



def bucket31Line : Finset (Fin 13) :=
  Finset.univ.filter fun v => v.val < 5

def bucket31Family : Fam13 := {bucket31Line}

theorem mem_of_singleton_incidence_eq_one {L : Finset (Fin 13)} {v : Fin 13}
    (h : incidenceAt {L} v = 1) : v ∈ L := by
  by_contra hv
  have h0 : incidenceAt {L} v = 0 := by
    simp [incidenceAt, hv]
  omega

theorem notmem_of_singleton_incidence_eq_zero {L : Finset (Fin 13)} {v : Fin 13}
    (h : incidenceAt {L} v = 0) : v ∉ L := by
  by_contra hv
  have hfil : ({L} : Fam13).filter (fun a => v ∈ a) = {L} := by
    rw [Finset.filter_eq_self]
    intro x hx
    simp at hx
    subst x
    exact hv
  have h1 : incidenceAt {L} v = 1 := by
    simp [incidenceAt, hfil]
  omega

theorem incidence_nonzero_le_one_of_all_zero_mem (F : Fam13)
    (hlin : LinearFamily F)
    (hall0 : ∀ a ∈ F, (0 : Fin 13) ∈ a)
    {v : Fin 13} (hv : v ≠ 0) :
    incidenceAt F v ≤ 1 := by
  unfold incidenceAt
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hne
  have haF : a ∈ F := (Finset.mem_filter.mp ha).1
  have hbF : b ∈ F := (Finset.mem_filter.mp hb).1
  have hav : v ∈ a := (Finset.mem_filter.mp ha).2
  have hbv : v ∈ b := (Finset.mem_filter.mp hb).2
  have ha0 : (0 : Fin 13) ∈ a := hall0 a haF
  have hb0 : (0 : Fin 13) ∈ b := hall0 b hbF
  have hpair : ({0, v} : Finset (Fin 13)) ⊆ a ∩ b := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · simp [ha0, hb0]
    · simp [hav, hbv]
  have hcardpair : (({0, v} : Finset (Fin 13))).card = 2 := Finset.card_pair hv.symm
  have hlepair := Finset.card_le_card hpair
  have hlinab := hlin a haF b hbF hne
  omega

theorem eq_bucket31Family_of_profile_one (F : Fam13)
    (hhigh : ∀ v : Fin 13, 5 ≤ v.val → incidenceAt F v = 0)
    (h0 : incidenceAt F 0 = 1) (h1 : incidenceAt F 1 = 1)
    (h2 : incidenceAt F 2 = 1) (h3 : incidenceAt F 3 = 1)
    (h4 : incidenceAt F 4 = 1)
    (hc : F.card = 1) :
    F = bucket31Family := by
  rcases Finset.card_eq_one.mp hc with ⟨L, hL⟩
  subst F
  have hm0 : (0 : Fin 13) ∈ L := mem_of_singleton_incidence_eq_one h0
  have hm1 : (1 : Fin 13) ∈ L := mem_of_singleton_incidence_eq_one h1
  have hm2 : (2 : Fin 13) ∈ L := mem_of_singleton_incidence_eq_one h2
  have hm3 : (3 : Fin 13) ∈ L := mem_of_singleton_incidence_eq_one h3
  have hm4 : (4 : Fin 13) ∈ L := mem_of_singleton_incidence_eq_one h4
  have hn5 : (5 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 5 (by norm_num))
  have hn6 : (6 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 6 (by norm_num))
  have hn7 : (7 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 7 (by norm_num))
  have hn8 : (8 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 8 (by norm_num))
  have hn9 : (9 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 9 (by norm_num))
  have hn10 : (10 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 10 (by norm_num))
  have hn11 : (11 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 11 (by norm_num))
  have hn12 : (12 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 12 (by norm_num))
  congr 1
  ext v
  fin_cases v <;> simp [bucket31Line, hm0, hm1, hm2, hm3, hm4,
    hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

theorem false_of_profile_three (F : Fam13)
    (hlin : LinearFamily F)
    (h0 : incidenceAt F 0 = 3) (h1 : incidenceAt F 1 = 2)
    (hc : F.card = 3) : False := by
  have h0card : incidenceAt F 0 = F.card := by omega
  have hall0 : ∀ a ∈ F, (0 : Fin 13) ∈ a := by
    unfold incidenceAt at h0card
    exact Finset.card_filter_eq_iff.mp h0card
  have hle1 : incidenceAt F 1 ≤ 1 := by
    apply incidence_nonzero_le_one_of_all_zero_mem F hlin hall0
    norm_num
  omega



theorem bucket31_family_unique (F : Fam13)
    (hvalid : ValidBigline F) (hbucket : bucketCode F = 31) :
    F = bucket31Family := by
  have hclass := incidence_profile_classification F hvalid.1 hbucket
  rcases hclass with hcase | hcase
  · rcases hcase with ⟨h0, h1, h2, h3, h4, hc⟩
    have hwsum : (∑ v : Fin 13, incidenceAt F v * vertexWeight v) = 31 := by
      rw [weighted_incidence_sum_eq_bucketCode F]
      exact hbucket
    have hhigh : ∀ v : Fin 13, 5 ≤ v.val → incidenceAt F v = 0 := by
      intro v hv
      exact incidence_eq_zero_of_weighted31 hwsum hv
    exact eq_bucket31Family_of_profile_one F hhigh h0 h1 h2 h3 h4 hc
  · rcases hcase with ⟨h0, h1, h2, h3, h4, hc⟩
    exact False.elim (false_of_profile_three F hvalid.2.1 h0 h1 hc)

theorem bucket31Family_eq_parentRow31 :
    bucket31Family = ([31] : List Nat).toFinset.image (decode 13) := by
  decide +kernel

#print axioms bucket31Family_eq_parentRow31

#print axioms bucket31_family_unique

end L3Bucket31Coverage
