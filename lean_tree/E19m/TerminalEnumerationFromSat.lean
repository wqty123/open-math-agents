import E19m.E2ETarget

/-!
Terminal-enumeration completeness extracted from exact-target saturation.

This module isolates the enumeration half of the old end-to-end proof.  It does **not**
use terminal colorings; it only proves that every exact-support large family containing
the anchored core is represented, up to vertex permutation, by a catalog node.  Terminal
row checking is a separate certificate obligation.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E E19SatTarget E19TargetViability

namespace E19TerminalEnumerationFromSat

/-- Exact-support terminal enumeration completeness for one anchored candidate catalog. -/
def CatalogTerminalComplete (target : ℕ) (core candL : List ℕ) (mem : List ℕ → Bool) : Prop :=
  ∀ H : Fam,
    (∀ A ∈ H, 3 ≤ A.card ∧ A.card ≤ 5) →
    (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →
    costF H ≤ 23 →
    (H.biUnion id).card = target →
    (∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf core candL []) ⊆ H) →
    ∃ t : List ℕ, mem t = true ∧ ∃ e : Fin 13 ≃ Fin 13,
      stateOf core candL t = img e H

theorem catalogTerminalComplete_of_saturation {target : ℕ} {core candL : List ℕ}
    {candC : List (ℕ × ℕ)} {perms : List ℕ} {mem : List ℕ → Bool}
    {nodes : List (List ℕ × List (ℕ × List ℕ))}
    (hsat : satOKTarget target core candL candC perms mem nodes = true)
    (hc : candL = candList core) (hcc : candC = candCost candL)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ ws, (t, ws) ∈ nodes)
    (hroot : mem [] = true) :
    CatalogTerminalComplete target core candL mem := by
  classical
  intro H hsz hlinear hcost hsupp hcore
  obtain ⟨σ, hσ⟩ := hcore
  let states : {t // mem t = true} → Fam := fun t => stateOf core candL t.val
  have hstep : ∀ (i : {t // mem t = true}) (e : Fin 13 ≃ Fin 13) W B, states i = img e W →
      Legal W B → B ∉ W → completionViable H W B →
      ∃ i' e', states i' = img e' (insert B W) := by
    intro i e W B h hL hBW hv
    obtain ⟨t', hm', e', h'⟩ := sat_step_target (H:=H) (W:=W) (B:=B)
      hsat hc hcc hperm hmem i.val i.property e h hL hBW hv hsupp.symm
    exact ⟨⟨t', hm'⟩, e', h'⟩
  have hlegal := legal_of_family (H := H) hsz
    (fun A hA B hB hne => hlinear A hA B hB hne) hcost
  obtain ⟨⟨t, ht⟩, e, hte⟩ := reach_large_family_exact_target states hstep
    (i0 := ⟨[], hroot⟩) (e0 := σ.symm) (C := img σ (stateOf core candL [])) (H := H)
    (by simp only [states]; rw [img_symm_img]) hσ hsz hcost hlegal
  exact ⟨t, ht, e, hte⟩

#print axioms E19TerminalEnumerationFromSat.catalogTerminalComplete_of_saturation

end E19TerminalEnumerationFromSat
