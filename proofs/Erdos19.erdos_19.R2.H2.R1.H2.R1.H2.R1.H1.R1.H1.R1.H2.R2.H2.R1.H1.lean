import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1
import Mathlib

/-! Copyright (c) 2026 The Lean-Proofs Authors and the lean-proofs contributors.
The compression and useful-pair arguments below are adapted from
https://github.com/plby/lean-proofs, `ErdosProblems/Erdos19`, Apache-2.0.
They are the finite content of Proposition 5.3 of Kang--Kelly--Kühn--Methuku--
Osthus: sufficiently many pairwise-intersecting useful pairs yield enough
disjoint pairs to compress an edge coloring into the target palette. -/

open Finset

section UsefulPairCompression

universe u

variable {n : ℕ}

lemma exists_injective_mem_of_card_le {I A : Type*} [Fintype I] [Finite A]
    (S : I → Finset A) (hcard : ∀ i, Fintype.card I ≤ (S i).card) :
    ∃ f : I → A, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  let := Fintype.ofFinite A
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective S).mp
  intro T
  by_cases hT : T.Nonempty
  · obtain ⟨i, hi⟩ := hT
    calc
      T.card ≤ Fintype.card I := Finset.card_le_univ T
      _ ≤ (S i).card := hcard i
      _ ≤ (T.biUnion S).card :=
        Finset.card_le_card (Finset.subset_biUnion_of_mem S hi)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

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

/-- The useful-pair selection argument, generalized to labeled finite hyperedges. -/
theorem edge_coloring_of_useful_pairs {E : Type*} [Fintype E] [DecidableEq E]
    (edge : E → Finset (Fin n)) {n' t : ℕ} (hn : 2 ≤ n')
    (left right : Fin t → E)
    (hendpoints : Function.Injective (Sum.elim left right))
    (hall_intersect : ∀ (a b : Fin t ⊕ Fin t), a ≠ b →
      ((edge (Sum.elim left right a)) ∩ (edge (Sum.elim left right b))).Nonempty)
    (huseful : ∀ i, ((edge (left i)) ∩ (edge (right i))).Nonempty ∧
      (((Finset.univ : Finset E).filter fun g => g ≠ left i ∧ g ≠ right i ∧
        ((edge (left i)) ∩ (edge g)).Nonempty ∧
        ((edge (right i)) ∩ (edge g)).Nonempty).card ≤ n' - 2))
    (hcard : Fintype.card E = n' + t) :
    ∃ c : E → Fin n', ∀ e f : E, e ≠ f → ((edge e) ∩ (edge f)).Nonempty → c e ≠ c f := by
  classical
  let endpoint : Fin t ⊕ Fin t → E := Sum.elim left right
  have endpoint_injective : Function.Injective endpoint := hendpoints
  let common (e f : E) : Finset E :=
    (Finset.univ : Finset E).filter fun g => g ≠ e ∧ g ≠ f ∧
      ((edge e) ∩ (edge g)).Nonempty ∧ ((edge f) ∩ (edge g)).Nonempty
  let forbidden (i : Fin t) : Finset E := common (left i) (right i) ∪ {left i, right i}
  let candidate (i : Fin t) : Finset E := (Finset.univ : Finset E) \ forbidden i
  have hforbidden (i : Fin t) : (forbidden i).card ≤ n' := by
    calc
      (forbidden i).card ≤ (common (left i) (right i)).card + ({left i, right i} : Finset E).card :=
        Finset.card_union_le _ _
      _ ≤ (n' - 2) + 2 := by
        exact Nat.add_le_add (huseful i).2 Finset.card_le_two
      _ = n' := by omega
  have hcandidate (i : Fin t) : t ≤ (candidate i).card := by
    rw [Finset.card_univ_sdiff, hcard]
    have hi := hforbidden i
    omega
  obtain ⟨z, z_injective, hz⟩ :=
    exists_injective_mem_of_card_le candidate (by simpa using hcandidate)
  have hz_not_forbidden (i : Fin t) : z i ∉ forbidden i := by
    exact (Finset.mem_sdiff.mp (hz i)).2
  have hz_ne_left (i : Fin t) : z i ≠ left i := by
    intro h
    apply hz_not_forbidden i
    exact Finset.mem_union_right _ (by simp [h])
  have hz_ne_right (i : Fin t) : z i ≠ right i := by
    intro h
    apply hz_not_forbidden i
    exact Finset.mem_union_right _ (by simp [h])
  have hz_ne_endpoint (i : Fin t) (a : Fin t ⊕ Fin t) : z i ≠ endpoint a := by
    intro hza
    by_cases hal : a = Sum.inl i
    · subst a
      exact hz_ne_left i (by simpa [endpoint] using hza)
    by_cases har : a = Sum.inr i
    · subst a
      exact hz_ne_right i (by simpa [endpoint] using hza)
    have hal' : a ≠ Sum.inl i := hal
    have har' : a ≠ Sum.inr i := har
    have hmeet_left : (edge (endpoint a) ∩ edge (left i)).Nonempty := by
      simpa [endpoint] using hall_intersect a (Sum.inl i) hal'
    have hmeet_right : (edge (endpoint a) ∩ edge (right i)).Nonempty := by
      simpa [endpoint] using hall_intersect a (Sum.inr i) har'
    have ha_ne_left : endpoint a ≠ left i := by
      intro ha
      apply hal'
      apply endpoint_injective
      simpa [endpoint] using ha
    have ha_ne_right : endpoint a ≠ right i := by
      intro ha
      apply har'
      apply endpoint_injective
      simpa [endpoint] using ha
    have ha_common : endpoint a ∈ common (left i) (right i) := by
      change endpoint a ∈ (Finset.univ : Finset E).filter (fun g => g ≠ left i ∧ g ≠ right i ∧
        ((edge (left i)) ∩ (edge g)).Nonempty ∧ ((edge (right i)) ∩ (edge g)).Nonempty)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ha_ne_left, ha_ne_right, ?_, ?_⟩
      · simpa [Finset.inter_comm] using hmeet_left
      · simpa [Finset.inter_comm] using hmeet_right
    apply hz_not_forbidden i
    exact Finset.mem_union_left _ (by simpa [hza] using ha_common)
  have hsome_disjoint (i : Fin t) :
      Disjoint (edge (left i)) (edge (z i)) ∨ Disjoint (edge (right i)) (edge (z i)) := by
    by_cases hl : Disjoint (edge (left i)) (edge (z i))
    · exact Or.inl hl
    right
    by_contra hr
    have hz_common : z i ∈ common (left i) (right i) := by
      change z i ∈ (Finset.univ : Finset E).filter (fun g => g ≠ left i ∧ g ≠ right i ∧
        ((edge (left i)) ∩ (edge g)).Nonempty ∧ ((edge (right i)) ∩ (edge g)).Nonempty)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hz_ne_left i, hz_ne_right i, ?_, ?_⟩
      · exact Finset.not_disjoint_iff_nonempty_inter.mp hl
      · exact Finset.not_disjoint_iff_nonempty_inter.mp hr
    exact hz_not_forbidden i (Finset.mem_union_left _ hz_common)
  let chooseLeft (i : Fin t) : Prop := Disjoint (edge (left i)) (edge (z i))
  let chosen (i : Fin t) : E := if chooseLeft i then left i else right i
  let side (i : Fin t) : Fin t ⊕ Fin t :=
    if chooseLeft i then Sum.inl i else Sum.inr i
  have chosen_eq_endpoint (i : Fin t) : chosen i = endpoint (side i) := by
    simp only [chosen, side, endpoint, chooseLeft]
    split <;> rfl
  have pairIndex_side (i : Fin t) : (Sum.elim id id (side i) : Fin t) = i := by
    simp only [side]
    split <;> rfl
  have side_injective : Function.Injective side := by
    intro i j hij
    have := congrArg (Sum.elim id id) hij
    simpa only [pairIndex_side] using this
  have chosen_injective : Function.Injective chosen := by
    intro i j hij
    apply side_injective
    apply endpoint_injective
    simpa only [← chosen_eq_endpoint] using hij
  have hchosen_disjoint (i : Fin t) : Disjoint (edge (chosen i)) (edge (z i)) := by
    by_cases hl : chooseLeft i
    · simp [chosen, hl, chooseLeft]
    · simpa [chosen, hl] using (hsome_disjoint i).resolve_left hl
  have hchosen_z_injective : Function.Injective (Sum.elim chosen z) := by
    intro a b hab
    rcases a with i | i <;> rcases b with j | j
    · exact congrArg Sum.inl (chosen_injective hab)
    · exfalso
      exact hz_ne_endpoint j (side i) (by
        rw [← chosen_eq_endpoint]
        exact hab.symm)
    · exfalso
      exact hz_ne_endpoint i (side j) (by
        rw [← chosen_eq_endpoint]
        exact hab)
    · exact congrArg Sum.inr (z_injective hab)
  apply edge_coloring_of_disjoint_pairs edge chosen z hchosen_z_injective
    hchosen_disjoint
  omega

end UsefulPairCompression


section

open Finset

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro n t K hn ht hconfig
  classical
  obtain ⟨left, right, hinj, hall, huseful⟩ := hconfig
  have hcardE : Fintype.card K = n + t := by
    rw [Fintype.card_coe, ht]
  exact edge_coloring_of_useful_pairs (fun e : K => e.val) hn left right hinj hall huseful hcardE

end
