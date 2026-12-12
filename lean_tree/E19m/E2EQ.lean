import E19m.SatQ

/-!
End-to-end anchored proof using the representative-only saturation quotient checker.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E E19SatQ

namespace E19E2EQ

theorem e2eQ {core candL perms : List ℕ} {mem : List ℕ → Bool}
    {nodes : List (List ℕ × List QW)} {terms : List TW}
    (hsat : satQOK core candL perms mem nodes = true) (hc : candL = candList core)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ gs, (t, gs) ∈ nodes) (hroot : mem [] = true)
    (hterm : termOK core candL (nodes.map Prod.fst) terms = true)
    (H : Fam) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf core candL []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  classical
  set Hl := H.filter (fun A => 3 ≤ A.card) with hHl
  obtain ⟨σ, hσ⟩ := hcore
  let states : {t // mem t = true} → Fam := fun t => stateOf core candL t.val
  have hstep : ∀ (i : {t // mem t = true}) (e : Fin 13 ≃ Fin 13) W B, states i = img e W → Legal W B →
      ∃ i' e', states i' = img e' (insert B W) := by
    intro i e W B h hL
    obtain ⟨t', hm', e', h'⟩ := satQ_step hsat hc hperm hmem i.val i.property e W B h hL
    exact ⟨⟨t', hm'⟩, e', h'⟩
  have hlegal := legal_of_family (H := Hl)
    (fun A hA => ⟨(mem_filter.mp hA).2, hle5 A hA⟩)
    (fun A hA B hB hne => hlinear A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne) hcost
  obtain ⟨⟨t, ht⟩, e, hte⟩ := reach_large_family states Legal hstep (i0 := ⟨[], hroot⟩)
    (e0 := σ.symm) (C := img σ (stateOf core candL [])) (H := Hl)
    (by simp only [states]; rw [img_symm_img]) hσ hlegal
  have hbig : supBig (blocksOf core candL t) = true := by
    have h1 : popc (supBits (blocksOf core candL t)) = ((stateOf core candL t).biUnion id).card := by
      rw [← card_decode, decode_supBits]; rfl
    have h2 : stateOf core candL t = img e Hl := hte
    simp only [supBig, decide_eq_true_eq, h1, h2, card_supp_img]
    exact hsupp
  have hkey : t ∈ nodes.map Prod.fst := by
    obtain ⟨gs, hgs⟩ := hmem t ht
    exact List.mem_map.mpr ⟨(t, gs), hgs, rfl⟩
  let states' : {t // t ∈ nodes.map Prod.fst ∧ supBig (blocksOf core candL t) = true} → Fam :=
    fun t => stateOf core candL t.val
  exact color_of_reached states' (fun i => termOK_sound hterm i.property.1 i.property.2)
    H hsize hlinear ⟨⟨t, hkey, hbig⟩, e, hte⟩

end E19E2EQ
