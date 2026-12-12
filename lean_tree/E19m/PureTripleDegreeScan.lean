import E19m.WeightedGoodIso
import E19m.SizeInterMaximality
import Mathlib.Tactic

open Finset E19Atomic E19AtomicMask E19Sat
open E19WeightedDegreeDeletion SizeInterMaximality

namespace E19PureTripleDegreeScan

abbrev Fam := Finset (Finset (Fin 13))

/-- Double-counting incidence: the vertex-degree sum of a candidate line is exactly the
sum of its intersection sizes with the parent family. -/
theorem sig_eq_sum_inter_card (F : Fam) (x : Finset (Fin 13)) :
    sig F x = ∑ m ∈ F, (m ∩ x).card := by
  classical
  unfold sig
  rw [Finset.sum_congr rfl (fun v hv => E19WeightedGoodIso.deg_eq_sum F v)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← Finset.sum_filter]
  rw [show x.filter (fun v => v ∈ m) = m ∩ x by
    ext v
    simp [Finset.mem_inter, and_comm]]
  simp

#print axioms sig_eq_sum_inter_card

/-- For a fresh candidate that is pairwise linear against the parent, its SI intersection
count is exactly the vertex-degree sum.  This is the pure-triple/cost-20 simplification:
the scan counter can be computed directly from vertex degrees. -/
theorem sig_eq_interCount_of_linear_candidate
    (F : Fam) (x : Finset (Fin 13)) (hx : x ∉ F)
    (hpair : ∀ m ∈ F, (m ∩ x).card ≤ 1) :
    sig F x = interCount F x := by
  classical
  rw [sig_eq_sum_inter_card]
  unfold interCount
  apply Finset.sum_congr rfl
  intro m hm
  have hnot : m ≠ x := by
    intro hEq
    subst x
    exact hx hm
  by_cases hi : Intersects m x
  · have hpos : 0 < (m ∩ x).card := by
      rcases hi with ⟨v,hv⟩
      exact Finset.card_pos.mpr ⟨v,hv⟩
    have hle := hpair m hm
    have hcard : (m ∩ x).card = 1 := by omega
    simp [hnot, hi, hcard]
  · have hempty : (m ∩ x).card = 0 := by
      rw [Finset.card_eq_zero]
      unfold Intersects at hi
      simpa using hi
    simp [hnot, hi, hempty]

#print axioms sig_eq_interCount_of_linear_candidate

/-- For an existing line in a pairwise-linear family, the vertex-degree sum counts the
line itself once per vertex.  Hence base SI intersection count is `sig - card`. -/
theorem sig_eq_interCount_add_card_of_mem_linear
    {F : Fam} {m : Finset (Fin 13)} (hm : m ∈ F)
    (hlin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) :
    sig F m = interCount F m + m.card := by
  classical
  rw [sig_eq_sum_inter_card]
  have hsplit := Finset.sum_erase_add F (fun u => (u ∩ m).card) hm
  rw [← hsplit]
  have hself : (m ∩ m).card = m.card := by rw [Finset.inter_self]
  rw [hself]
  have hsumeq : (∑ x ∈ F.erase m, (x ∩ m).card) = interCount F m := by
    have hselfterm : (if m ≠ m ∧ Intersects m m then 1 else 0) = 0 := by simp
    have herase : (∑ u ∈ F.erase m, (if u ≠ m ∧ Intersects u m then 1 else 0)) =
        ∑ u ∈ F, (if u ≠ m ∧ Intersects u m then 1 else 0) := by
      exact Finset.sum_erase F hselfterm
    unfold interCount
    rw [← herase]
    apply Finset.sum_congr rfl
    intro u hu
    have huF : u ∈ F := (Finset.mem_erase.mp hu).2
    have hne : u ≠ m := (Finset.mem_erase.mp hu).1
    have hle := hlin u huF m hm hne
    by_cases hi : Intersects u m
    · have hpos : 0 < (u ∩ m).card := by
        rcases hi with ⟨v,hv⟩
        exact Finset.card_pos.mpr ⟨v,hv⟩
      have hcard : (u ∩ m).card = 1 := by omega
      simp [hne, hi, hcard]
    · have hempty : (u ∩ m).card = 0 := by
        rw [Finset.card_eq_zero]
        unfold Intersects at hi
        simpa using hi
      simp [hne, hi, hempty]
  rw [hsumeq, Nat.add_comm]

#print axioms sig_eq_interCount_add_card_of_mem_linear

/-- Size-three specialization used by cost-20 pure-triple scan parents. -/
theorem sig_eq_interCount_add_three_of_mem_linear
    {F : Fam} {m : Finset (Fin 13)} (hm : m ∈ F) (hcard : m.card = 3)
    (hlin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) :
    sig F m = interCount F m + 3 := by
  rw [sig_eq_interCount_add_card_of_mem_linear hm hlin, hcard]

#print axioms sig_eq_interCount_add_three_of_mem_linear

/-- General linear-family form of the same calculation.  For every legal fresh candidate,
the candidate intersection count is its vertex-degree sum; for every existing line, the
base intersection count is its degree sum minus its cardinality.  Hence the size/intersection
scan never needs line×line intersection counters: vertex degrees are sufficient. -/
theorem tiedPass_iff_degree_sum_of_linear
    (F : Fam) (x : Finset (Fin 13)) (hx : x ∉ F)
    (hlin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hpair : ∀ m ∈ F, (m ∩ x).card ≤ 1) :
    TiedPass F x ↔
      ∀ m ∈ F, m.card = x.card →
        sig F x ≥ sig F m - m.card + (if Intersects m x then 1 else 0) := by
  classical
  constructor
  · intro htied m hm htie
    have hxc : sig F x = interCount F x :=
      sig_eq_interCount_of_linear_candidate F x hx hpair
    have hmsig := sig_eq_interCount_add_card_of_mem_linear hm hlin
    have hbase : interCount F m = sig F m - m.card := by omega
    have h := htied m hm htie
    rwa [← hxc, hbase] at h
  · intro hdeg m hm htie
    have hxc : sig F x = interCount F x :=
      sig_eq_interCount_of_linear_candidate F x hx hpair
    have hmsig := sig_eq_interCount_add_card_of_mem_linear hm hlin
    have hbase : interCount F m = sig F m - m.card := by omega
    have h := hdeg m hm htie
    rwa [← hxc, hbase]

#print axioms tiedPass_iff_degree_sum_of_linear

/-- Within one scan lane all tied parent lines have the candidate's cardinality, so the
base-count subtraction is a lane constant.  Maxbase/argmax can therefore be computed from
raw vertex-degree sums without any line-size-dependent arithmetic. -/
theorem tiedPass_iff_degree_sum_constCard_of_linear
    (F : Fam) (x : Finset (Fin 13)) (hx : x ∉ F)
    (hlin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hpair : ∀ m ∈ F, (m ∩ x).card ≤ 1) :
    TiedPass F x ↔
      ∀ m ∈ F, m.card = x.card →
        sig F x ≥ sig F m - x.card + (if Intersects m x then 1 else 0) := by
  rw [tiedPass_iff_degree_sum_of_linear F x hx hlin hpair]
  apply forall_congr'
  intro m
  apply forall_congr'
  intro hm
  apply forall_congr'
  intro htie
  rw [htie]

#print axioms tiedPass_iff_degree_sum_constCard_of_linear

/-- In a pure-triple linear parent, the entire tied-pass arithmetic is a vertex-degree-sum
comparison.  `sig F x` is the candidate hit count, while `sig F m - 3` is the base count
of an existing triple.  This is the dominant cost-20 scan special case. -/
theorem tiedPass_iff_degree_sum_of_pureTriple
    (F : Fam) (x : Finset (Fin 13)) (hx : x ∉ F) (hxcard : x.card = 3)
    (hcardF : ∀ m ∈ F, m.card = 3)
    (hlin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hpair : ∀ m ∈ F, (m ∩ x).card ≤ 1) :
    TiedPass F x ↔
      ∀ m ∈ F, sig F x ≥ sig F m - 3 + (if Intersects m x then 1 else 0) := by
  classical
  constructor
  · intro htied m hm
    have hm3 := hcardF m hm
    have htie : m.card = x.card := by rw [hm3, hxcard]
    have h := htied m hm htie
    have hxc : sig F x = interCount F x :=
      sig_eq_interCount_of_linear_candidate F x hx hpair
    have hmsig := sig_eq_interCount_add_three_of_mem_linear hm hm3 hlin
    have hbase : interCount F m = sig F m - 3 := by omega
    rwa [← hxc, hbase] at h
  · intro hdeg m hm htie
    have hm3 := hcardF m hm
    have hxc : sig F x = interCount F x :=
      sig_eq_interCount_of_linear_candidate F x hx hpair
    have hmsig := sig_eq_interCount_add_three_of_mem_linear hm hm3 hlin
    have hbase : interCount F m = sig F m - 3 := by omega
    have h := hdeg m hm
    rwa [← hxc, hbase]

#print axioms tiedPass_iff_degree_sum_of_pureTriple

end E19PureTripleDegreeScan
