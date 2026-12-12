import E19m.MaxDeletionReach
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19WeightedDegreeDeletion

abbrev Fam := Finset (Finset (Fin 13))

def deg (W : Fam) (x : Fin 13) : ℕ := (W.filter fun U => x ∈ U).card

def sig (W : Fam) (e : Finset (Fin 13)) : ℕ := ∑ x ∈ e, deg W x

def maxSig (W : Fam) : ℕ := W.sup (sig W)

def sigW (weight : ℕ → ℕ) (W : Fam) (e : Finset (Fin 13)) : ℕ :=
  sig W e + weight e.card

def maxSigW (weight : ℕ → ℕ) (W : Fam) : ℕ := W.sup (sigW weight W)

def MaxDegW (weight : ℕ → ℕ) (H : Fam) (e : Finset (Fin 13)) : Prop :=
  ∀ u ∈ H, sigW weight H u ≤ sigW weight H e

def hitCountW (weight : ℕ → ℕ) (W : Fam) (e : Finset (Fin 13)) : ℕ :=
  (W.filter fun u => sigW weight W u = maxSigW weight W ∧ (u ∩ e).Nonempty).card

def hitBonusW (weight : ℕ → ℕ) (W : Fam) (e : Finset (Fin 13)) : ℕ :=
  min 1 (hitCountW weight W e)

def DegFilterW (weight : ℕ → ℕ) (W : Fam) (e : Finset (Fin 13)) : Prop :=
  maxSigW weight W + hitBonusW weight W e ≤ sigW weight (insert e W) e

def ValidFam (H : Fam) : Prop :=
  (∀ u ∈ H, 3 ≤ u.card ∧ u.card ≤ 5) ∧
  (∀ u ∈ H, ∀ v ∈ H, u ≠ v → (u ∩ v).card ≤ 1) ∧
  costF H ≤ 23

def DegGoodW (weight : ℕ → ℕ) (W : Fam) (e : Finset (Fin 13)) : Prop :=
  Legal W e ∧ DegFilterW weight W e

theorem exists_maxdegW (weight : ℕ → ℕ) (H : Fam) (hne : H.Nonempty) :
    ∃ e ∈ H, MaxDegW weight H e := by
  simpa [MaxDegW] using Finset.exists_max_image H (fun e => sigW weight H e) hne

theorem filter_erase_deg (H : Fam) (e : Finset (Fin 13)) (x : Fin 13) :
    ((H.erase e).filter fun U => x ∈ U) =
      (H.filter fun U => x ∈ U).erase e := by
  ext U
  by_cases hU : U = e <;> by_cases hx : x ∈ U <;> simp [hU, hx]

theorem deg_erase_add_indicator (H : Fam) (he : e ∈ H) (x : Fin 13) :
    deg (H.erase e) x + (if x ∈ e then 1 else 0) = deg H x := by
  unfold deg
  rw [filter_erase_deg]
  by_cases hx : x ∈ e
  · simp only [hx, if_true]
    have hef : e ∈ H.filter (fun U => x ∈ U) := by simp [he, hx]
    rw [Finset.card_erase_add_one hef]
  · simp only [hx, if_false, add_zero]
    have hef : e ∉ H.filter (fun U => x ∈ U) := by simp [hx]
    rw [Finset.erase_eq_of_notMem hef]

theorem sum_indicator_card_inter (u e : Finset (Fin 13)) :
    (∑ x ∈ u, if x ∈ e then 1 else 0) = (u ∩ e).card := by
  classical
  rw [← Finset.sum_filter]
  rw [show u.filter (fun x => x ∈ e) = u ∩ e by ext x; simp]
  simp

theorem sig_erase_add_inter (H : Fam) (he : e ∈ H) (u : Finset (Fin 13)) :
    sig (H.erase e) u + (u ∩ e).card = sig H u := by
  unfold sig
  rw [← sum_indicator_card_inter]
  rw [← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  exact deg_erase_add_indicator H he x


theorem sigW_erase_add_inter (weight : ℕ → ℕ) (H : Fam) (he : e ∈ H) (u : Finset (Fin 13)) :
    sigW weight (H.erase e) u + (u ∩ e).card = sigW weight H u := by
  unfold sigW
  have h := sig_erase_add_inter H he u
  omega

theorem costF_erase_add (H : Fam) {e : Finset (Fin 13)} (he : e ∈ H) :
    costF (H.erase e) + costof e.card = costF H := by
  unfold costF
  conv_rhs => rw [← Finset.insert_erase he]
  rw [Finset.sum_insert (Finset.notMem_erase e H)]
  exact Nat.add_comm _ _

theorem validFam_erase {H : Fam} {e : Finset (Fin 13)} (hV : ValidFam H) (he : e ∈ H) :
    ValidFam (H.erase e) := by
  obtain ⟨hsize, hlin, hcost⟩ := hV
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    exact hsize u ((Finset.mem_erase.mp hu).2)
  · intro u hu v hv huv
    exact hlin u ((Finset.mem_erase.mp hu).2) v ((Finset.mem_erase.mp hv).2) huv
  · have hle : costF (H.erase e) ≤ costF H := by
      unfold costF
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx; exact (Finset.mem_erase.mp hx).2
      · intro x hx hxnot; exact Nat.zero_le _
    exact le_trans hle hcost

theorem hitCountW_pos (weight : ℕ → ℕ) {W : Fam} {e : Finset (Fin 13)} :
    0 < hitCountW weight W e ↔
      ∃ u ∈ W, sigW weight W u = maxSigW weight W ∧ (u ∩ e).Nonempty := by
  unfold hitCountW
  rw [Finset.card_pos]
  constructor
  · intro h
    rcases h with ⟨u, hu⟩
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  · rintro ⟨u, huW, hsig, hmeet⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨huW, hsig, hmeet⟩⟩

theorem degdelete_filterW (weight : ℕ → ℕ) {H : Fam} {e : Finset (Fin 13)}
    (heH : e ∈ H)
    (hlin : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → (u ∩ v).card ≤ 1)
    (hmax : MaxDegW weight H e) : DegFilterW weight (H.erase e) e := by
  classical
  let W := H.erase e
  have hinsert : insert e W = H := Finset.insert_erase heH
  unfold DegFilterW
  rw [hinsert]
  by_cases hW : W.Nonempty
  · by_cases hh : 0 < hitCountW weight W e
    · have hbonus : hitBonusW weight W e = 1 := by
        unfold hitBonusW
        omega
      rw [hbonus]
      obtain ⟨u, huW, husig, hmeet⟩ := (hitCountW_pos weight).mp hh
      have huH : u ∈ H := (Finset.mem_erase.mp huW).2
      have hue : u ≠ e := (Finset.mem_erase.mp huW).1
      have hcardpos : 0 < (u ∩ e).card := Finset.card_pos.mpr hmeet
      have hcardle : (u ∩ e).card ≤ 1 := hlin u huH e heH hue
      have hcard1 : (u ∩ e).card = 1 := by omega
      have hsum := sigW_erase_add_inter weight H heH u
      rw [husig, hcard1] at hsum
      have hsigH : sigW weight H u = maxSigW weight W + 1 := hsum.symm
      have hm := hmax u huH
      rw [hsigH] at hm
      exact hm
    · have hc0 : hitCountW weight W e = 0 := by omega
      have hbonus : hitBonusW weight W e = 0 := by simp [hitBonusW, hc0]
      rw [hbonus]
      obtain ⟨u, huW, husup⟩ := Finset.exists_mem_eq_sup W hW (sigW weight W)
      have husig : sigW weight W u = maxSigW weight W := husup.symm
      have hnmeet : ¬(u ∩ e).Nonempty := by
        intro hm
        have hp : 0 < hitCountW weight W e := by
          apply (hitCountW_pos weight).mpr
          exact ⟨u, huW, husig, hm⟩
        omega
      have hempty : u ∩ e = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnmeet
      have hcard0 : (u ∩ e).card = 0 := by simp [hempty]
      have hsum := sigW_erase_add_inter weight H heH u
      rw [husig, hcard0] at hsum
      simp at hsum
      have huH : u ∈ H := (Finset.mem_erase.mp huW).2
      have hm := hmax u huH
      rw [← hsum] at hm
      exact hm
  · have hWeq : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW
    have hms : maxSigW weight W = 0 := by simp [maxSigW, hWeq]
    have hb : hitBonusW weight W e = 0 := by simp [hitBonusW, hitCountW, hWeq]
    rw [hms, hb]
    exact Nat.zero_le _

theorem degdelete_legal {H : Fam} {e : Finset (Fin 13)}
    (hV : ValidFam H) (heH : e ∈ H) : Legal (H.erase e) e := by
  obtain ⟨hsize, hlin, hcost⟩ := hV
  obtain ⟨h3, h5⟩ := hsize e heH
  refine ⟨h3, h5, ?_, ?_⟩
  · intro U hU
    have hUH : U ∈ H := (Finset.mem_erase.mp hU).2
    have hne : e ≠ U := by
      intro h
      exact (Finset.mem_erase.mp hU).1 h.symm
    exact hlin e heH U hUH hne
  · have hsum := costF_erase_add H heH
    omega

theorem degdelete_goodW (weight : ℕ → ℕ) {H : Fam} {e : Finset (Fin 13)}
    (hV : ValidFam H) (heH : e ∈ H) (hmax : MaxDegW weight H e) :
    DegGoodW weight (H.erase e) e := by
  exact ⟨degdelete_legal hV heH,
    degdelete_filterW weight heH hV.2.1 hmax⟩

/-- Constant-increment degree+size signatures instantiate the
canonicalization-free forward-completeness theorem.  The weight may depend only
on line size/cardinality, so it is unchanged by deletion of other lines. -/
theorem weighted_degree_maxdeletion_reach {ι : Type*} (states : ι → Fam)
    (weight : ℕ → ℕ)
    (hstep : ∀ i (e : Fin 13 ≃ Fin 13) W B,
      states i = img e W → DegGoodW weight W B →
      ∃ i' e', states i' = img e' (insert B W))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 (∅ : Fam)) :
    ∀ H, ValidFam H → ∃ i e, states i = img e H := by
  exact E19MaxDeletion.reach_family_maxdeletion states (DegGoodW weight) (MaxDegW weight) ValidFam hstep
    (fun H e hV he hmax => degdelete_goodW weight hV he hmax)
    (exists_maxdegW weight)
    (fun H e hV he => validFam_erase hV he)
    (i0 := i0) (e0 := e0) hroot

#print axioms weighted_degree_maxdeletion_reach
