import E19m.Core7Sat
import E19m.E2E
import E19m.Cost

open E19Sat E19E2E

set_option maxRecDepth 100000

def TERMS7 : List TW := [
  .none,
  .none,
  .none,
  .none,
  .none,
  .t0 14242959524133701664 307367106,
  .t0 6023672538691929419 4341211209,
  .t0 6023672538691929419 4341211147,
  .t0 14242959524133701664 307596418,
  .t0 7110342832369666432 145917154,
  .none,
  .none,
  .none,
  .none,
  .t0 6023672538691929419 4341211211,
  .none,
  .none,
  .none,
  .none,
  .none,
  .t0 6023672538691929419 4341211211,
  .none,
  .none,
  .none,
  .none,
  .none,
  .none,
  .none,
  .t0 12690164441661118505 9775225985]
theorem term7_ok : termOK CORE7 CAND7 (NODES7.map Prod.fst) TERMS7 = true := by decide +kernel

/-- core7 end-to-end: every large family containing a relabeled copy of core7
    (with the stated size / linearity / cost / support bounds) is properly 13-colorable. -/
theorem core7_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE7 CAND7 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  e2e sat7_all cand7_ok candc7_ok perms7_ok mem7_ok root7_ok term7_ok H hsize hlinear hle5 hcost hsupp hcore

#print axioms core7_colorable

/-- Same, for a complete linear space on 13 points with ≥ 55 lines: the cost bound is
    derived from pair counting (`E19Cost.costF_large_le`). -/
theorem core7_colorable_space (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ H, i ∈ e ∧ j ∈ e) (h55 : 55 ≤ H.card)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE7 CAND7 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  core7_colorable H hsize hlinear hle5 (E19Cost.costF_large_le H hsize hlinear hcov h55) hsupp hcore

#print axioms core7_colorable_space
