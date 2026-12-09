import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R2
import Mathlib

/-! Copyright (c) 2026 The Lean-Proofs Authors and the lean-proofs contributors.
Adapted from https://github.com/plby/lean-proofs, `ErdosProblems/Erdos19`,
Apache-2.0.  This is the direct disjoint-pair compression step (Observation 5.2
of Kang--Kelly--Kühn--Methuku--Osthus). -/

open Finset

section UsefulPairCompression

variable {n : ℕ}

/-- A coloring by compressed labels. -/
theorem edge_coloring_of_compression {E : Type*} [Fintype E]
    (edge : E → Finset (Fin n)) {C : Type*} [Fintype C] {k : ℕ} (label : E → C)
    (hlabel : ∀ ⦃e f : E⦄, e ≠ f → label e = label f → Disjoint (edge e) (edge f))
    (hcard : Fintype.card C ≤ k) :
    ∃ c : E → Fin k, ∀ e f : E, e ≠ f → ((edge e) ∩ (edge f)).Nonempty → c e ≠ c f := by
  classical
  have hcard' : Fintype.card C ≤ Fintype.card (Fin k) := by simpa using hcard
  obtain ⟨embedding : C ↪ Fin k⟩ :=
    Function.Embedding.nonempty_of_card_le hcard'
  refine ⟨fun e => embedding (label e), ?_⟩
  intro e f hef hinter hsame
  have hlabels : label e = label f := embedding.injective hsame
  have hdisjoint := hlabel hef hlabels
  obtain ⟨x, hx⟩ := hinter
  have hxe : x ∈ edge e := (Finset.mem_inter.mp hx).1
  have hxf : x ∈ edge f := (Finset.mem_inter.mp hx).2
  exact (Finset.disjoint_left.mp hdisjoint hxe) hxf

/-- Compress `t` disjoint pairs of hyperedges into `t` shared color labels. -/
theorem edge_coloring_of_disjoint_pairs {E : Type*} [Fintype E]
    (edge : E → Finset (Fin n)) {t k : ℕ} (left right : Fin t → E)
    (hendpoints : Function.Injective (Sum.elim left right))
    (hpairs : ∀ i, Disjoint (edge (left i)) (edge (right i)))
    (hcard : Fintype.card E ≤ k + t) :
    ∃ c : E → Fin k, ∀ e f : E, e ≠ f → ((edge e) ∩ (edge f)).Nonempty → c e ≠ c f := by
  classical
  let endpoint : Fin t ⊕ Fin t → E := Sum.elim left right
  have endpoint_injective : Function.Injective endpoint := hendpoints
  let rangeEquiv : (Fin t ⊕ Fin t) ≃ Set.range endpoint :=
    Equiv.ofInjective endpoint endpoint_injective
  let pairIndex : Fin t ⊕ Fin t → Fin t := Sum.elim id id
  let Label := Fin t ⊕ {e : E // e ∉ Set.range endpoint}
  let label : E → Label := fun e ↦
    if he : e ∈ Set.range endpoint then
      Sum.inl (pairIndex (rangeEquiv.symm ⟨e, he⟩))
    else Sum.inr ⟨e, he⟩
  have hlabel : ∀ ⦃e f : E⦄, e ≠ f → label e = label f → Disjoint (edge e) (edge f) := by
    intro e f hef hsame
    by_cases he : e ∈ Set.range endpoint
    · by_cases hf : f ∈ Set.range endpoint
      · simp only [label, dif_pos he, dif_pos hf] at hsame
        have hindex :
            pairIndex (rangeEquiv.symm ⟨e, he⟩) =
              pairIndex (rangeEquiv.symm ⟨f, hf⟩) :=
          Sum.inl_injective hsame
        have heq : endpoint (rangeEquiv.symm ⟨e, he⟩) = e := by
          exact congrArg Subtype.val (rangeEquiv.apply_symm_apply ⟨e, he⟩)
        have hfeq : endpoint (rangeEquiv.symm ⟨f, hf⟩) = f := by
          exact congrArg Subtype.val (rangeEquiv.apply_symm_apply ⟨f, hf⟩)
        generalize hse : rangeEquiv.symm ⟨e, he⟩ = se at hindex heq
        generalize hsf : rangeEquiv.symm ⟨f, hf⟩ = sf at hindex hfeq
        rcases se with i | i <;> rcases sf with j | j
        · have hij : i = j := by simpa [pairIndex] using hindex
          exfalso
          apply hef
          rw [← heq, ← hfeq, hij]
        · have hij : i = j := by simpa [pairIndex] using hindex
          subst j
          rw [← heq, ← hfeq]
          exact hpairs i
        · have hij : i = j := by simpa [pairIndex] using hindex
          subst j
          rw [← heq, ← hfeq]
          exact (hpairs i).symm
        · have hij : i = j := by simpa [pairIndex] using hindex
          exfalso
          apply hef
          rw [← heq, ← hfeq, hij]
      · have hcontra :
            (Sum.inl (pairIndex (rangeEquiv.symm ⟨e, he⟩)) : Label) =
              Sum.inr ⟨f, hf⟩ := by
          dsimp only [label] at hsame
          rw [dif_pos he, dif_neg hf] at hsame
          exact hsame
        exact (Sum.inl_ne_inr hcontra).elim
    · by_cases hf : f ∈ Set.range endpoint
      · have hcontra :
            (Sum.inr ⟨e, he⟩ : Label) =
              Sum.inl (pairIndex (rangeEquiv.symm ⟨f, hf⟩)) := by
          dsimp only [label] at hsame
          rw [dif_neg he, dif_pos hf] at hsame
          exact hsame
        exact (Sum.inr_ne_inl hcontra).elim
      · have hunmatched :
            (⟨e, he⟩ : {e : E // e ∉ Set.range endpoint}) = ⟨f, hf⟩ := by
          simp only [label, dif_neg he, dif_neg hf] at hsame
          exact Sum.inr_injective hsame
        exact (hef (congrArg Subtype.val hunmatched)).elim
  have hrange : (Set.range endpoint).ncard = 2 * t := by
    calc
      (Set.range endpoint).ncard = Nat.card (Fin t ⊕ Fin t) :=
        Set.ncard_range_of_injective endpoint_injective
      _ = Fintype.card (Fin t ⊕ Fin t) := Nat.card_eq_fintype_card
      _ = Fintype.card (Fin t) + Fintype.card (Fin t) := Fintype.card_sum
      _ = 2 * t := by simp [two_mul]
  have hrange_le : 2 * t ≤ Fintype.card E := by
    rw [← hrange]
    calc
      (Set.range endpoint).ncard ≤ (Set.univ : Set E).ncard :=
        Set.ncard_le_ncard (Set.range endpoint).subset_univ
      _ = Fintype.card E := by simp
  have hLabel : Fintype.card Label = t + (Fintype.card E - 2 * t) := by
    calc
      Fintype.card Label = Fintype.card (Fin t) +
          Fintype.card {e : E // e ∉ Set.range endpoint} := Fintype.card_sum
      _ = t + ((Set.range endpoint)ᶜ : Set E).ncard := by
        rw [Fintype.card_fin]
        congr 1
        change Fintype.card ((Set.range endpoint)ᶜ : Set E) = _
        exact Set.fintypeCard_eq_ncard _
      _ = t + (Fintype.card E - (Set.range endpoint).ncard) := by
        rw [Set.ncard_compl, Nat.card_eq_fintype_card]
      _ = t + (Fintype.card E - 2 * t) := by rw [hrange]
  apply edge_coloring_of_compression edge label hlabel
  rw [hLabel]
  omega


end UsefulPairCompression

section

open Finset

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R2.H1 := by
  intro n K hn hcomp
  classical
  obtain ⟨t, left, right, hinj, hpairs, hcard⟩ := hcomp
  have hcardE : Fintype.card K ≤ n + t := by
    rw [Fintype.card_coe]
    exact hcard
  exact edge_coloring_of_disjoint_pairs (fun e : K => e.val) left right hinj hpairs hcardE

end
