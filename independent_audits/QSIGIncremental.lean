import E19m.QSIGExactKey

open Finset E19Atomic E19AtomicMask E19Sat
open E19WeightedDegreeDeletion E19QsigInvariance

namespace E19QSIGIncremental

abbrev Fam := Finset (Finset (Fin 13))

theorem filter_insert_line (W : Fam) (B : Finset (Fin 13)) (x : Fin 13) :
    ((insert B W).filter fun U => x ∈ U) =
      if x ∈ B then insert B (W.filter fun U => x ∈ U) else W.filter fun U => x ∈ U := by
  ext U
  by_cases hx : x ∈ B <;> by_cases hU : U = B <;> simp [hx, hU]

theorem deg_insert_line (W : Fam) (B : Finset (Fin 13)) (hB : B ∉ W) (x : Fin 13) :
    deg (insert B W) x = deg W x + (if x ∈ B then 1 else 0) := by
  unfold deg
  rw [filter_insert_line]
  by_cases hx : x ∈ B
  · simp only [hx, if_true]
    have hnot : B ∉ W.filter (fun U => x ∈ U) := by
      intro hmem
      exact hB (Finset.mem_of_mem_filter B hmem)
    rw [Finset.card_insert_of_notMem hnot]
  · simp only [hx, if_false, add_zero]

theorem sig_insert_line (W : Fam) (B u : Finset (Fin 13)) (hB : B ∉ W) :
    sig (insert B W) u = sig W u + (u ∩ B).card := by
  unfold sig
  rw [← sum_indicator_card_inter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  exact deg_insert_line W B hB x

theorem qprimary_insert_line (W : Fam) (B u : Finset (Fin 13)) (hB : B ∉ W) :
    qprimary (insert B W) u = qprimary W u + (u ∩ B).card := by
  unfold qprimary sigW
  rw [sig_insert_line W B u hB]
  omega

theorem qprimary_insert_candidate (W : Fam) (B : Finset (Fin 13)) (hB : B ∉ W) :
    qprimary (insert B W) B = (∑ x ∈ B, deg W x) + 6 * B.card := by
  unfold qprimary sigW sig
  have hinter : (∑ x ∈ B, if x ∈ B then 1 else 0) = B.card := by simp
  calc
    (∑ x ∈ B, deg (insert B W) x) + 5 * B.card
        = (∑ x ∈ B, (deg W x + (if x ∈ B then 1 else 0))) + 5 * B.card := by
          apply congrArg (· + 5 * B.card)
          apply Finset.sum_congr rfl
          intro x hx
          exact deg_insert_line W B hB x
    _ = (∑ x ∈ B, deg W x) + (∑ x ∈ B, if x ∈ B then 1 else 0) + 5 * B.card := by
          rw [Finset.sum_add_distrib]
    _ = (∑ x ∈ B, deg W x) + 6 * B.card := by
          rw [hinter]
          omega


/-- Inner endpoint-degree sum used by `codeg`. -/
def innerCodeg (W : Fam) (U : Finset (Fin 13)) (x : Fin 13) : ℕ :=
  ∑ y ∈ U.erase x, deg W y

theorem erased_endpoint_indicator_zero
    (W : Fam) (B U : Finset (Fin 13))
    (hlegal : ∀ V ∈ W, (B ∩ V).card ≤ 1)
    (hU : U ∈ W) {x : Fin 13} (hxB : x ∈ B) (hxU : x ∈ U) :
    (∑ y ∈ U.erase x, if y ∈ B then 1 else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro y hy
  by_cases hyB : y ∈ B
  · exfalso
    rcases Finset.mem_erase.mp hy with ⟨hyne, hyU⟩
    have hxinter : x ∈ B ∩ U := Finset.mem_inter.mpr ⟨hxB, hxU⟩
    have hyinter : y ∈ B ∩ U := Finset.mem_inter.mpr ⟨hyB, hyU⟩
    have hxy : x = y := (Finset.card_le_one.mp (hlegal U hU)) x hxinter y hyinter
    exact hyne hxy.symm
  · simp [hyB]

theorem innerCodeg_insert_existing_line
    (W : Fam) (B U : Finset (Fin 13))
    (hB : B ∉ W)
    (hlegal : ∀ V ∈ W, (B ∩ V).card ≤ 1)
    (hU : U ∈ W) {x : Fin 13} (hxB : x ∈ B) (hxU : x ∈ U) :
    innerCodeg (insert B W) U x = innerCodeg W U x := by
  unfold innerCodeg
  calc
    (∑ y ∈ U.erase x, deg (insert B W) y)
        = ∑ y ∈ U.erase x, (deg W y + (if y ∈ B then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro y hy
          exact deg_insert_line W B hB y
    _ = (∑ y ∈ U.erase x, deg W y) +
          (∑ y ∈ U.erase x, if y ∈ B then 1 else 0) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ y ∈ U.erase x, deg W y := by
          rw [erased_endpoint_indicator_zero W B U hlegal hU hxB hxU]
          omega


theorem innerCodeg_insert_candidate
    (W : Fam) (B : Finset (Fin 13)) (hB : B ∉ W) {x : Fin 13} (hxB : x ∈ B) :
    innerCodeg (insert B W) B x =
      ((∑ y ∈ B, deg W y) - deg W x) + (B.card - 1) := by
  unfold innerCodeg
  have hind : (∑ y ∈ B.erase x, if y ∈ B then 1 else 0) = (B.erase x).card := by
    calc
      (∑ y ∈ B.erase x, if y ∈ B then 1 else 0)
          = ∑ y ∈ B.erase x, 1 := by
            apply Finset.sum_congr rfl
            intro y hy
            have hmem : y ∈ B := Finset.mem_of_mem_erase hy
            simp [hmem]
      _ = (B.erase x).card := by simp
  calc
    (∑ y ∈ B.erase x, deg (insert B W) y)
        = ∑ y ∈ B.erase x, (deg W y + (if y ∈ B then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro y hy
          exact deg_insert_line W B hB y
    _ = (∑ y ∈ B.erase x, deg W y) +
          (∑ y ∈ B.erase x, if y ∈ B then 1 else 0) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ y ∈ B.erase x, deg W y) + (B.card - 1) := by
          rw [hind, Finset.card_erase_of_mem hxB]
    _ = ((∑ y ∈ B, deg W y) - deg W x) + (B.card - 1) := by
          have hsum := Finset.sum_erase_add B (fun y => deg W y) hxB
          omega

#print axioms innerCodeg_insert_candidate


theorem codeg_insert_candidate
    (W : Fam) (B : Finset (Fin 13)) (hB : B ∉ W)
    (hlegal : ∀ V ∈ W, (B ∩ V).card ≤ 1)
    {x : Fin 13} (hxB : x ∈ B) :
    codeg (insert B W) x =
      codeg W x + (((∑ y ∈ B, deg W y) - deg W x) + (B.card - 1)) := by
  unfold codeg
  rw [Finset.sum_insert hB]
  have hparent :
      (∑ U ∈ W, if x ∈ U then innerCodeg (insert B W) U x else 0) =
        ∑ U ∈ W, if x ∈ U then innerCodeg W U x else 0 := by
    apply Finset.sum_congr rfl
    intro U hU
    by_cases hxU : x ∈ U
    · simp only [hxU, if_true]
      exact innerCodeg_insert_existing_line W B U hB hlegal hU hxB hxU
    · simp [hxU]
  change (if x ∈ B then innerCodeg (insert B W) B x else 0) +
    (∑ U ∈ W, if x ∈ U then innerCodeg (insert B W) U x else 0) =
      codeg W x + (((∑ y ∈ B, deg W y) - deg W x) + (B.card - 1))
  rw [hparent]
  simp only [hxB, if_true]
  rw [innerCodeg_insert_candidate W B hB hxB]
  simp only [codeg, innerCodeg]
  omega

#print axioms codeg_insert_candidate


theorem qsec_insert_candidate
    (W : Fam) (B : Finset (Fin 13)) (hB : B ∉ W)
    (hlegal : ∀ V ∈ W, (B ∩ V).card ≤ 1) :
    qsec (insert B W) B =
      ∑ x ∈ B,
        (codeg W x + (((∑ y ∈ B, deg W y) - deg W x) + (B.card - 1))) ^ 2 := by
  unfold qsec
  apply Finset.sum_congr rfl
  intro x hx
  rw [codeg_insert_candidate W B hB hlegal hx]

#print axioms qsec_insert_candidate


theorem innerCodeg_insert_outside
    (W : Fam) (B U : Finset (Fin 13)) (hB : B ∉ W)
    {x : Fin 13} (hxB : x ∉ B) :
    innerCodeg (insert B W) U x = innerCodeg W U x + (U ∩ B).card := by
  unfold innerCodeg
  calc
    (∑ y ∈ U.erase x, deg (insert B W) y)
        = ∑ y ∈ U.erase x, (deg W y + (if y ∈ B then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro y hy
          exact deg_insert_line W B hB y
    _ = (∑ y ∈ U.erase x, deg W y) +
          (∑ y ∈ U.erase x, if y ∈ B then 1 else 0) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ y ∈ U.erase x, deg W y) +
          (∑ y ∈ U, if y ∈ B then 1 else 0) := by
          congr 1
          exact Finset.sum_erase U (f := fun y => if y ∈ B then 1 else 0) (by simp [hxB])
    _ = (∑ y ∈ U.erase x, deg W y) + (U ∩ B).card := by
          rw [E19WeightedDegreeDeletion.sum_indicator_card_inter]

theorem card_inter_eq_hit_indicator
    (B U : Finset (Fin 13)) (hle : (B ∩ U).card ≤ 1) :
    (U ∩ B).card = if (U ∩ B).Nonempty then 1 else 0 := by
  have hle' : (U ∩ B).card ≤ 1 := by
    rwa [Finset.inter_comm] at hle
  by_cases hn : (U ∩ B).Nonempty
  · simp only [hn, if_true]
    have hpos : 0 < (U ∩ B).card := Finset.card_pos.mpr hn
    omega
  · simp only [hn, if_false]
    have hempty : U ∩ B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hempty]

/-- Parent-side hit increment for an endpoint outside the inserted candidate. -/
def parentHitInc (W : Fam) (B : Finset (Fin 13)) (x : Fin 13) : ℕ :=
  ∑ U ∈ W, if x ∈ U ∧ (U ∩ B).Nonempty then 1 else 0

#print axioms innerCodeg_insert_outside
#print axioms card_inter_eq_hit_indicator


theorem codeg_insert_outside
    (W : Fam) (B : Finset (Fin 13)) (hB : B ∉ W)
    (hlegal : ∀ V ∈ W, (B ∩ V).card ≤ 1)
    {x : Fin 13} (hxB : x ∉ B) :
    codeg (insert B W) x = codeg W x + parentHitInc W B x := by
  unfold codeg parentHitInc
  rw [Finset.sum_insert hB]
  simp only [hxB, if_false, zero_add]
  have hpoint : ∀ U ∈ W,
      (if x ∈ U then innerCodeg (insert B W) U x else 0) =
        (if x ∈ U then innerCodeg W U x else 0) +
          (if x ∈ U ∧ (U ∩ B).Nonempty then 1 else 0) := by
    intro U hU
    by_cases hxU : x ∈ U
    · simp only [hxU, if_true]
      rw [innerCodeg_insert_outside W B U hB hxB]
      rw [card_inter_eq_hit_indicator B U (hlegal U hU)]
      by_cases hn : (U ∩ B).Nonempty
      · simp [hn]
      · simp [hn]
    · simp [hxU]
  calc
    (∑ U ∈ W, if x ∈ U then ∑ y ∈ U.erase x, deg (insert B W) y else 0)
        = ∑ U ∈ W, if x ∈ U then innerCodeg (insert B W) U x else 0 := by
          rfl
    _ = ∑ U ∈ W,
          ((if x ∈ U then innerCodeg W U x else 0) +
            (if x ∈ U ∧ (U ∩ B).Nonempty then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro U hU
          exact hpoint U hU
    _ = (∑ U ∈ W, if x ∈ U then innerCodeg W U x else 0) +
          (∑ U ∈ W, if x ∈ U ∧ (U ∩ B).Nonempty then 1 else 0) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ U ∈ W, if x ∈ U then ∑ y ∈ U.erase x, deg W y else 0) +
          (∑ U ∈ W, if x ∈ U ∧ (U ∩ B).Nonempty then 1 else 0) := by
          rfl

#print axioms codeg_insert_outside


theorem qsec_insert_line_parentside
    (W : Fam) (B u : Finset (Fin 13)) (hB : B ∉ W)
    (hlegal : ∀ V ∈ W, (B ∩ V).card ≤ 1) :
    qsec (insert B W) u =
      ∑ x ∈ u,
        (if x ∈ B then
          codeg W x + (((∑ y ∈ B, deg W y) - deg W x) + (B.card - 1))
        else
          codeg W x + parentHitInc W B x) ^ 2 := by
  unfold qsec
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hxB : x ∈ B
  · simp only [hxB, if_true]
    rw [codeg_insert_candidate W B hB hlegal hxB]
  · simp only [hxB, if_false]
    rw [codeg_insert_outside W B hB hlegal hxB]

#print axioms qsec_insert_line_parentside

#print axioms deg_insert_line
#print axioms sig_insert_line
#print axioms qprimary_insert_line
#print axioms qprimary_insert_candidate

end E19QSIGIncremental
