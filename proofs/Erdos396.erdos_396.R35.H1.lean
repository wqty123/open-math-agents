import OMAReductions.R_Erdos396_erdos_396_R35
import Mathlib

/-! Proof of the shifted-window binomial divisibility step. -/

namespace OMA.R_Erdos396_erdos_396_R35_proof

open Nat

lemma offcenter_identity (k n : ℕ) (hkn : k < n) :
    ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) =
      n.centralBinom * (n.descFactorial (k + 1)) := by
  have h1 : n + k + 1 ≤ 2 * n := by omega
  have hb := Nat.choose_mul_factorial_mul_factorial h1
  have hsub1 : 2 * n - (n + k + 1) = n - k - 1 := by omega
  rw [hsub1] at hb
  have hE := Nat.factorial_mul_descFactorial (show k + 1 ≤ n + k + 1 by omega)
  have hsubE : n + k + 1 - (k + 1) = n := by omega
  rw [hsubE] at hE
  have hD := Nat.factorial_mul_descFactorial (show k + 1 ≤ n by omega)
  have hsubD : n - (k + 1) = n - k - 1 := by omega
  rw [hsubD] at hD
  have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at hc
  have hC : n.centralBinom = (2 * n).choose n := rfl
  have hz : 0 < n ! * (n - k - 1)! := by positivity
  apply Nat.mul_left_cancel hz
  calc
    n ! * (n - k - 1)! *
        (((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)))
        = ((2 * n).choose (n + k + 1)) * (n + k + 1)! * (n - k - 1)! := by
          rw [← hE]
          ring
    _ = (2 * n)! := hb
    _ = (2 * n).choose n * n ! * n ! := hc.symm
    _ = n.centralBinom * n ! * n ! := by rw [← hC]
    _ = n ! * (n - k - 1)! * (n.centralBinom * n.descFactorial (k + 1)) := by
          rw [← hD]
          ring

end OMA.R_Erdos396_erdos_396_R35_proof

namespace OMA.R_Erdos396_erdos_396_R35_proof

lemma adjacent_not_dvd (k n p : ℕ) (hkn : k < n) (hp : p.Prime) (hpgt : 2 * k + 1 < p)
    (hpD : p ∣ n.descFactorial (k + 1)) :
    ¬ p ∣ (n + k + 1).descFactorial (k + 1) := by
  intro hpE
  rw [Nat.descFactorial_eq_prod_range] at hpD hpE
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpD
  obtain ⟨j, hj, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpE
  have hiK : i ≤ k := by
    have : i < k + 1 := Finset.mem_range.mp hi
    omega
  have hjK : j ≤ k := by
    have : j < k + 1 := Finset.mem_range.mp hj
    omega
  have hin : i ≤ n := by omega
  have hjn : j ≤ n + k + 1 := by omega
  let d := k + 1 + i - j
  have hdpos : 0 < d := by omega
  have hdle : d ≤ 2 * k + 1 := by omega
  have hle : n - i ≤ n + k + 1 - j := by omega
  have hdiff : (n + k + 1 - j) - (n - i) = d := by omega
  have hpd : p ∣ d := by
    rw [← hdiff]
    exact Nat.dvd_sub hpj hpi
  have hp_le_d : p ≤ d := Nat.le_of_dvd hdpos hpd
  omega

end OMA.R_Erdos396_erdos_396_R35_proof

namespace OMA.R_Erdos396_erdos_396_R35_proof

lemma square_dvd_iff (k n : ℕ) (hkn : k < n) :
    n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (n.descFactorial (k + 1)) ^ 2 ∣
        ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) := by
  let D := n.descFactorial (k + 1)
  let E := (n + k + 1).descFactorial (k + 1)
  let C := n.centralBinom
  let B := (2 * n).choose (n + k + 1)
  have hid : B * E = C * D := offcenter_identity k n hkn
  have hD : 0 < D := by
    rw [Nat.descFactorial_pos]
    omega
  constructor
  · rintro ⟨m, hm⟩
    change C = D * m at hm
    rw [hid, hm]
    use m
    ring
  · intro h
    rw [hid] at h
    have hcomm : C * D = D * C := Nat.mul_comm C D
    have hsq : D ^ 2 = D * D := by ring
    rw [hcomm, hsq] at h
    exact (Nat.mul_dvd_mul_iff_left hD).mp h

lemma prime_square_forcing (k n p : ℕ) (hkn : k < n) (hp : p.Prime)
    (hpgt : 2 * k + 1 < p) (hpD : p ∣ n.descFactorial (k + 1))
    (hdiv : n.descFactorial (k + 1) ∣ n.centralBinom) :
    p ^ 2 ∣ (2 * n).choose (n + k + 1) := by
  let D := n.descFactorial (k + 1)
  let E := (n + k + 1).descFactorial (k + 1)
  let C := n.centralBinom
  let B := (2 * n).choose (n + k + 1)
  have hid : B * E = C * D := offcenter_identity k n hkn
  have hpnot : ¬ p ∣ E := adjacent_not_dvd k n p hkn hp hpgt hpD
  obtain ⟨m, hm⟩ := hdiv
  obtain ⟨t, ht⟩ := hpD
  change C = D * m at hm
  change D = p * t at ht
  have hp2 : p ^ 2 ∣ B * E := by
    use t ^ 2 * m
    rw [hid, hm, ht]
    ring
  have hpE : p.Coprime E := hp.coprime_iff_not_dvd.mpr hpnot
  have hcop : (p ^ 2).Coprime E :=
    (Nat.coprime_pow_left_iff (by norm_num) p E).mpr hpE
  exact hcop.dvd_of_dvd_mul_left (by rwa [Nat.mul_comm] at hp2)

lemma erdos396_h1_core (k n : ℕ) (hkn : k < n) :
    ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1)) =
      n.centralBinom * (n.descFactorial (k + 1)) ∧
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (n.descFactorial (k + 1)) ^ 2 ∣
        ((2 * n).choose (n + k + 1)) * ((n + k + 1).descFactorial (k + 1))) ∧
    (∀ p : ℕ, p.Prime → 2 * k + 1 < p → p ∣ n.descFactorial (k + 1) →
      ¬ p ∣ (n + k + 1).descFactorial (k + 1) ∧
      (n.descFactorial (k + 1) ∣ n.centralBinom → p ^ 2 ∣ (2 * n).choose (n + k + 1))) := by
  refine ⟨offcenter_identity k n hkn, square_dvd_iff k n hkn, ?_⟩
  intro p hp hpgt hpD
  exact ⟨adjacent_not_dvd k n p hkn hp hpgt hpD,
    prime_square_forcing k n p hkn hp hpgt hpD⟩

end OMA.R_Erdos396_erdos_396_R35_proof

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R35.H1 := by
  intro k n hkn
  exact OMA.R_Erdos396_erdos_396_R35_proof.erdos396_h1_core k n hkn
