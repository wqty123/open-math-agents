import OMAReductions.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1

-- Step opg-decomposing-k-arc-strong-tournament-into-k-spanning-strong-digraphs.R1.H1: hypothesis H1 of reduction opg-decomposing-k-arc-strong-tournament-into-k-spanning-strong-digraphs.R1
-- Credit: @rongou

namespace OMA.P_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1_H1

open OMA.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs
open Finset

/-- Digraph determined by a finite set of arcs. -/
private def ofArcs {V : Type} (A : Finset (V × V)) : Digraph V where
  Adj u v := (u, v) ∈ A

/-- Reversed digraph. -/
private def rev {V : Type} (G : Digraph V) : Digraph V where
  Adj u v := G.Adj v u

/-- Strong arc decomposition into two arc-disjoint spanning strong subdigraphs. -/
private def HasSAD {V : Type} (G : Digraph V) : Prop :=
  ∃ col : V → V → Fin 2, ∀ i : Fin 2,
    IsStrong ({ Adj := fun u v => G.Adj u v ∧ col u v = i } : Digraph V)

private lemma hasSAD_of_disjoint_sets {V : Type} [DecidableEq V] {G : Digraph V}
    (C0 C1 : Finset (V × V))
    (h0 : ∀ p ∈ C0, G.Adj p.1 p.2)
    (h1 : ∀ p ∈ C1, G.Adj p.1 p.2)
    (hdisj : Disjoint C0 C1)
    (hs0 : IsStrong (ofArcs C0))
    (hs1 : IsStrong (ofArcs C1)) : HasSAD G := by
  refine ⟨fun u v => if (u, v) ∈ C1 then 1 else 0, fun i u v => ?_⟩
  fin_cases i
  · have h := hs0 u v
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      refine ih.tail ⟨h0 _ hbc, ?_⟩
      have hnot : _ ∉ C1 := Finset.disjoint_left.mp hdisj hbc
      simp [hnot]
  · have h := hs1 u v
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      refine ih.tail ⟨h1 _ hbc, ?_⟩
      simp only [ofArcs] at hbc
      simp [hbc]

private lemma isStrong_mono {V : Type} {G H : Digraph V} (hsub : ∀ u v, G.Adj u v → H.Adj u v)
    (hs : IsStrong G) : IsStrong H := by
  intro u v
  induction hs u v with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (hsub _ _ hbc)

private lemma isStrong_of_hub {V : Type} {G : Digraph V} (r : V)
    (hout : ∀ v, Relation.ReflTransGen G.Adj r v)
    (hin : ∀ v, Relation.ReflTransGen G.Adj v r) : IsStrong G :=
  fun u v => (hin u).trans (hout v)

private lemma reflTransGen_rev_iff {V : Type} {G : Digraph V} {u v : V} :
    Relation.ReflTransGen (rev G).Adj u v ↔ Relation.ReflTransGen G.Adj v u := by
  constructor <;> intro h
  · induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head hbc ih
  · induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head hbc ih

private lemma isStrong_rev {V : Type} {G : Digraph V} (h : IsStrong G) : IsStrong (rev G) :=
  fun u v => reflTransGen_rev_iff.mpr (h v u)

private lemma isTournament_rev {V : Type} {G : Digraph V} (h : IsTournament G) :
    IsTournament (rev G) :=
  ⟨h.1, fun u v huv => (h.2 v u huv.symm)⟩

private lemma hasSAD_of_rev {V : Type} {G : Digraph V} (h : HasSAD (rev G)) : HasSAD G := by
  rcases h with ⟨col, hcol⟩
  refine ⟨fun u v => col v u, fun i u v => ?_⟩
  have hr := hcol i v u
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc ih

/-- Out-cut of `S` in `G`. -/
private noncomputable def outCut {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) (S : Finset V) : Finset (V × V) := by
  classical
  exact (S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)

/-- In-cut of `S` in `G`. -/
private noncomputable def inCut {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) (S : Finset V) : Finset (V × V) := by
  classical
  exact (Sᶜ ×ˢ S).filter (fun p => G.Adj p.1 p.2)

private lemma mem_outCut {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    {S : Finset V} {p : V × V} :
    p ∈ outCut G S ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 := by
  classical
  simp [outCut, and_assoc]

private lemma mem_inCut {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    {S : Finset V} {p : V × V} :
    p ∈ inCut G S ↔ p.1 ∉ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2 := by
  classical
  simp [inCut, and_assoc]

private lemma inCut_eq_outCut_compl {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) (S : Finset V) : inCut G S = outCut G Sᶜ := by
  ext p
  simp [mem_inCut, mem_outCut]

private lemma card_inCut_rev {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) (S : Finset V) : (inCut (rev G) S).card = (outCut G S).card := by
  refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp
    rw [mem_inCut] at hp
    rw [mem_outCut]
    exact ⟨hp.2.1, hp.1, hp.2.2⟩
  · intro p _ q _ h
    exact Prod.swap_injective h
  · intro p hp
    rw [mem_outCut] at hp
    refine ⟨p.swap, ?_, Prod.swap_swap p⟩
    rw [mem_inCut]
    exact ⟨hp.2.1, hp.1, hp.2.2⟩

private lemma card_outCut_rev {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) (S : Finset V) : (outCut (rev G) S).card = (inCut G S).card := by
  rw [← card_inCut_rev (rev G) S]
  rfl

private lemma isStrong_iff_outCut_nonempty {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) :
    IsStrong G ↔ ∀ S : Finset V, S.Nonempty → S ≠ univ → (outCut G S).Nonempty := by
  classical
  constructor
  · intro hs S hne hnu
    obtain ⟨u, hu⟩ := hne
    have hne_c : Sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact hnu (by rw [← Finset.compl_empty, ← h, compl_compl])
    obtain ⟨v, hv⟩ := hne_c
    have hpath := hs u v
    have hex : ∀ {x y : V}, Relation.ReflTransGen G.Adj x y → x ∈ S → y ∉ S →
        ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
      intro x y hxy
      induction hxy with
      | refl => intro hx hnx; exact (hnx hx).elim
      | @tail b c _ hbc ih =>
        intro hx hnc
        by_cases hb : b ∈ S
        · exact ⟨b, hb, c, hnc, hbc⟩
        · exact ih hx hb
    obtain ⟨a, ha, b, hb, hab⟩ := hex hpath hu (Finset.mem_compl.mp hv)
    exact ⟨(a, b), mem_outCut.mpr ⟨ha, hb, hab⟩⟩
  · intro hcut u v
    let S : Finset V := univ.filter (fun w => Relation.ReflTransGen G.Adj u w)
    have huS : u ∈ S := mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩
    have hSu : S = univ := by
      by_contra hnu
      obtain ⟨⟨a, b⟩, hab⟩ := hcut S ⟨u, huS⟩ hnu
      rw [mem_outCut] at hab
      have ha : Relation.ReflTransGen G.Adj u a := (mem_filter.mp hab.1).2
      have hb : b ∈ S := mem_filter.mpr ⟨mem_univ _, ha.tail hab.2.2⟩
      exact hab.2.1 hb
    have hvS : v ∈ S := hSu ▸ mem_univ v
    exact (mem_filter.mp hvS).2

private lemma isKArcStrong_two_iff {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) :
    IsKArcStrong G 2 ↔ ∀ S : Finset V, S.Nonempty → S ≠ univ → 2 ≤ (outCut G S).card := by
  classical
  constructor
  · intro h2 S hne hnu
    by_contra hlt
    push Not at hlt
    have hdel : IsStrong (deleteArcs G (outCut G S)) := h2 (outCut G S) hlt
    obtain ⟨⟨a, b⟩, hab⟩ := (isStrong_iff_outCut_nonempty _).mp hdel S hne hnu
    rw [mem_outCut] at hab
    exact hab.2.2.2 (mem_outCut.mpr ⟨hab.1, hab.2.1, hab.2.2.1⟩)
  · intro hcut F hF
    rw [isStrong_iff_outCut_nonempty]
    intro S hne hnu
    have hcard : F.card < (outCut G S).card := lt_of_lt_of_le hF (hcut S hne hnu)
    have hdiff : (outCut G S \ F).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : outCut G S ⊆ F := Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact Nat.not_lt.mpr (Finset.card_le_card hsub) hcard
    obtain ⟨⟨a, b⟩, hab⟩ := hdiff
    rw [mem_sdiff, mem_outCut] at hab
    exact ⟨(a, b), mem_outCut.mpr ⟨hab.1.1, hab.1.2.1, hab.1.2.2, hab.2⟩⟩

private lemma isKArcStrong_two_inCut {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (h2 : IsKArcStrong G 2) (S : Finset V) (hne : S.Nonempty) (hnu : S ≠ univ) :
    2 ≤ (inCut G S).card := by
  rw [inCut_eq_outCut_compl]
  have hne' : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hnu (by rw [← Finset.compl_empty, ← h, compl_compl])
  have hnu' : Sᶜ ≠ univ := by
    intro h
    have he : S = ∅ := by rw [← compl_univ, ← h, compl_compl]
    exact hne.ne_empty he
  exact (isKArcStrong_two_iff G).mp h2 Sᶜ hne' hnu'

private lemma isKArcStrong_two_rev {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (h2 : IsKArcStrong G 2) : IsKArcStrong (rev G) 2 := by
  rw [isKArcStrong_two_iff]
  intro S hne hnu
  rw [card_outCut_rev]
  exact isKArcStrong_two_inCut h2 S hne hnu

/-- Out-degree and in-degree in `G`. -/
private noncomputable def outDeg {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) (v : V) : ℕ := by
  classical
  exact (univ.filter (fun w => G.Adj v w)).card

private noncomputable def inDeg {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) (v : V) : ℕ := by
  classical
  exact (univ.filter (fun w => G.Adj w v)).card

private lemma outDeg_eq_card_outCut {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hloopless : ∀ v, ¬ G.Adj v v) (v : V) :
    outDeg G v = (outCut G {v}).card := by
  classical
  unfold outDeg
  refine Finset.card_bij (fun w _ => (v, w)) ?_ ?_ ?_
  · intro w hw
    rw [mem_filter] at hw
    rw [mem_outCut]
    refine ⟨mem_singleton_self v, ?_, hw.2⟩
    intro hmem
    rw [mem_singleton] at hmem
    exact hloopless v ((hmem : w = v) ▸ hw.2)
  · intro w1 _ w2 _ h
    exact (Prod.mk.inj h).2
  · intro p hp
    rw [mem_outCut] at hp
    have hp1 : p.1 = v := mem_singleton.mp hp.1
    refine ⟨p.2, mem_filter.mpr ⟨mem_univ _, hp1 ▸ hp.2.2⟩, Prod.ext hp1.symm rfl⟩

private lemma inDeg_eq_card_inCut {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hloopless : ∀ v, ¬ G.Adj v v) (v : V) :
    inDeg G v = (inCut G {v}).card := by
  classical
  have h1 : inDeg G v = outDeg (rev G) v := rfl
  rw [h1, outDeg_eq_card_outCut (G := rev G) hloopless v, card_outCut_rev]

private lemma two_le_outDeg {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) (h2 : IsKArcStrong G 2) (hn : 2 ≤ Fintype.card V) (v : V) :
    2 ≤ outDeg G v := by
  rw [outDeg_eq_card_outCut hT.1 v]
  refine (isKArcStrong_two_iff G).mp h2 {v} (singleton_nonempty v) ?_
  intro heq
  have hc := congrArg Finset.card heq
  simp at hc
  omega

private lemma two_le_inDeg {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) (h2 : IsKArcStrong G 2) (hn : 2 ≤ Fintype.card V) (v : V) :
    2 ≤ inDeg G v :=
  two_le_outDeg (isTournament_rev hT) (isKArcStrong_two_rev h2) hn v

private lemma outDeg_add_inDeg {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) (v : V) :
    outDeg G v + inDeg G v + 1 = Fintype.card V := by
  classical
  unfold outDeg inDeg
  have hdisj : Disjoint (univ.filter (fun w => G.Adj v w)) (univ.filter (fun w => G.Adj w v)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := (mem_filter.mp hw1).2
    have h2 := (mem_filter.mp hw2).2
    have hne : v ≠ w := fun heq => hT.1 v (heq ▸ h1)
    exact (hT.2 v w hne).mp h1 h2
  have hunion : univ.filter (fun w => G.Adj v w) ∪ univ.filter (fun w => G.Adj w v) =
      univ.erase v := by
    ext w
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro (h | h) heq
      · exact hT.1 v (heq ▸ h)
      · exact hT.1 v (heq ▸ h)
    · intro hne
      by_cases h : G.Adj v w
      · exact Or.inl h
      · exact Or.inr ((hT.2 w v hne).mpr h)
  rw [← card_union_of_disjoint hdisj, hunion, card_erase_of_mem (mem_univ v), card_univ]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- Tournament cut-degree identity on any subset `S`:
`2 * |outCut G S| + |S| * (|S| - 1) = 2 * ∑ v ∈ S, outDeg G v`. -/
private lemma tournament_outCut_identity {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) (S : Finset V) :
    2 * (outCut G S).card + S.card * (S.card - 1) = 2 * ∑ v ∈ S, outDeg G v := by
  classical
  let intr : Finset (V × V) := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  have hsum_deg : ∑ v ∈ S, outDeg G v = intr.card + (outCut G S).card := by
    have h1 : ∑ v ∈ S, outDeg G v = ((S ×ˢ (univ : Finset V)).filter (fun p => G.Adj p.1 p.2)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold outDeg
      rw [Finset.card_filter]
    rw [h1]
    have hdisj : Disjoint intr (outCut G S) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [mem_outCut] at hp2
      exact hp2.2.1 (mem_product.mp (mem_filter.mp hp1).1).2
    rw [← card_union_of_disjoint hdisj]
    congr 1
    ext p
    simp only [mem_filter, mem_product, mem_univ, and_true, mem_union, intr, mem_outCut]
    constructor
    · rintro ⟨hp1, hadj⟩
      by_cases hp2 : p.2 ∈ S
      · exact Or.inl ⟨⟨hp1, hp2⟩, hadj⟩
      · exact Or.inr ⟨hp1, hp2, hadj⟩
    · rintro (⟨⟨hp1, _⟩, hadj⟩ | ⟨hp1, _, hadj⟩) <;> exact ⟨hp1, hadj⟩
  have hintr : 2 * intr.card = S.card * (S.card - 1) := by
    let revIntr := intr.image Prod.swap
    have hdisj : Disjoint intr revIntr := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨q, hq, hqp⟩ := mem_image.mp hp2
      have h1 := (mem_filter.mp hp1).2
      have h2 := (mem_filter.mp hq).2
      have hpq : q = p.swap := by rw [← hqp, Prod.swap_swap]
      subst hpq
      have hne : p.1 ≠ p.2 := fun heq => hT.1 p.1 (heq ▸ h1)
      exact (hT.2 p.1 p.2 hne).mp h1 h2
    have hunion : intr ∪ revIntr = (S ×ˢ S).filter (fun p => p.1 ≠ p.2) := by
      ext p
      simp only [mem_union, mem_filter, mem_product, intr, revIntr, mem_image]
      constructor
      · rintro (⟨⟨h1, h2⟩, hadj⟩ | ⟨q, ⟨⟨h1, h2⟩, hadj⟩, hqp⟩)
        · exact ⟨⟨h1, h2⟩, fun heq => hT.1 p.1 (heq ▸ hadj)⟩
        · subst hqp
          refine ⟨⟨h2, h1⟩, fun heq => ?_⟩
          have hq : q.2 = q.1 := heq
          rw [hq] at hadj
          exact hT.1 q.1 hadj
      · rintro ⟨⟨h1, h2⟩, hne⟩
        by_cases hadj : G.Adj p.1 p.2
        · exact Or.inl ⟨⟨h1, h2⟩, hadj⟩
        · exact Or.inr ⟨p.swap, ⟨⟨h2, h1⟩, (hT.2 p.2 p.1 hne.symm).mpr hadj⟩, Prod.swap_swap p⟩
    have hcard_rev : revIntr.card = intr.card :=
      Finset.card_image_of_injective _ Prod.swap_injective
    have hcard_off : ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card = S.card * (S.card - 1) := by
      rw [Finset.card_filter, Finset.sum_product]
      have hrow : ∀ x ∈ S, (∑ y ∈ S, if x ≠ y then 1 else 0) = S.card - 1 := by
        intro x hx
        rw [← Finset.card_filter]
        have heq : S.filter (fun y => x ≠ y) = S.erase x := by
          ext y; simp [ne_comm, and_comm]
        rw [heq, Finset.card_erase_of_mem hx]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
    have htot := card_union_of_disjoint hdisj
    rw [hunion, hcard_rev, hcard_off] at htot
    omega
  omega

/-! ### Section 2: Generalized Lovász (1976) 2-Branching Lemma -/

/-- In-cut of `W` in an arc subset `A : Finset (V × V)`. -/
private noncomputable def arcInCut {V : Type} [DecidableEq V]
    (A : Finset (V × V)) (W : Finset V) : Finset (V × V) := by
  classical
  exact A.filter (fun p => p.1 ∉ W ∧ p.2 ∈ W)

private lemma arcInCut_submodular {V : Type} [DecidableEq V]
    (A : Finset (V × V)) (X Y : Finset V) :
    (arcInCut A (X ∩ Y)).card + (arcInCut A (X ∪ Y)).card ≤
      (arcInCut A X).card + (arcInCut A Y).card := by
  classical
  simp only [arcInCut, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h1 : p.1 ∈ X <;> by_cases h2 : p.1 ∈ Y <;>
    by_cases h3 : p.2 ∈ X <;> by_cases h4 : p.2 ∈ Y <;>
    simp [h1, h2, h3, h4]

private lemma arcInCut_sdiff_eq_of_dst_mem {V : Type} [DecidableEq V]
    (A B : Finset (V × V)) (W V₀ : Finset V)
    (hB : ∀ p ∈ B, p.2 ∈ V₀) (hdisj : Disjoint W V₀) :
    arcInCut (A \ B) W = arcInCut A W := by
  classical
  ext p
  simp only [arcInCut, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨⟨hpA, _⟩, h1, h2⟩; exact ⟨hpA, h1, h2⟩
  · rintro ⟨hpA, h1, h2⟩
    refine ⟨⟨hpA, fun hpB => ?_⟩, h1, h2⟩
    exact Finset.disjoint_left.mp hdisj h2 (hB p hpB)

/-- Generalized Lovász 2-branching step: extend an acyclic out-forest `(V₀, A₀)` by one vertex. -/
private lemma lovasz_step {V : Type} [Fintype V] [DecidableEq V]
    (D A₀ : Finset (V × V)) (V₀ R₂ : Finset V)
    (_hA₀_sub : A₀ ⊆ D)
    (hA₀_dst : ∀ p ∈ A₀, p.2 ∈ V₀)
    (hV₀_lt : V₀ ≠ univ)
    (hinv_disj : ∀ W : Finset V, W.Nonempty → Disjoint W V₀ →
      2 ≤ (arcInCut D W).card + if Disjoint W R₂ then 0 else 1)
    (hinv_meet : ∀ W : Finset V, W.Nonempty → ¬ Disjoint W V₀ → Disjoint W R₂ →
      1 ≤ (arcInCut (D \ A₀) W).card) :
    ∃ p ∈ D \ A₀, p.1 ∈ V₀ ∧ p.2 ∉ V₀ ∧
      ∀ W : Finset V, W.Nonempty → ¬ Disjoint W (insert p.2 V₀) → Disjoint W R₂ →
        1 ≤ (arcInCut (D \ insert p A₀) W).card := by
  classical
  let Rem := D \ A₀
  have htight_cond : ∀ p ∈ Rem, p.1 ∈ V₀ → p.2 ∉ V₀ →
      (∀ X : Finset V, X.Nonempty → ¬ Disjoint X V₀ → Disjoint X R₂ →
        p.1 ∉ X → p.2 ∈ X → 2 ≤ (arcInCut Rem X).card) →
      ∀ W : Finset V, W.Nonempty → ¬ Disjoint W (insert p.2 V₀) → Disjoint W R₂ →
        1 ≤ (arcInCut (D \ insert p A₀) W).card := by
    intro p hpR hp1 hp2 hsafe W hWne hWmeet hWR₂
    have hRem_eq : D \ insert p A₀ = Rem.erase p := by
      ext q; simp [Rem, and_left_comm]
    rw [hRem_eq]
    by_cases hpIn : p ∈ arcInCut Rem W
    · have hp_cut : p.1 ∉ W ∧ p.2 ∈ W := (mem_filter.mp hpIn).2
      have hcard_eq : (arcInCut (Rem.erase p) W).card + 1 = (arcInCut Rem W).card := by
        have heq : arcInCut (Rem.erase p) W = (arcInCut Rem W).erase p := by
          ext q; simp [arcInCut, and_comm, and_left_comm, and_assoc]
        rw [heq, Finset.card_erase_add_one hpIn]
      by_cases hWV₀ : Disjoint W V₀
      · have h2 : 2 ≤ (arcInCut D W).card := by
          have := hinv_disj W hWne hWV₀
          simpa [hWR₂] using this
        rw [← arcInCut_sdiff_eq_of_dst_mem D A₀ W V₀ hA₀_dst hWV₀] at h2
        dsimp only [Rem] at hcard_eq ⊢
        omega
      · have h2 := hsafe W hWne hWV₀ hWR₂ hp_cut.1 hp_cut.2
        omega
    · have heq : arcInCut (Rem.erase p) W = arcInCut Rem W := by
        ext q
        simp only [arcInCut, mem_filter, mem_erase]
        constructor
        · rintro ⟨⟨_, hqR⟩, h1, h2⟩; exact ⟨hqR, h1, h2⟩
        · rintro ⟨hqR, h1, h2⟩
          refine ⟨⟨?_, hqR⟩, h1, h2⟩
          rintro rfl
          exact hpIn (mem_filter.mpr ⟨hqR, h1, h2⟩)
      rw [heq]
      by_cases hWV₀ : Disjoint W V₀
      · have h2 : 2 ≤ (arcInCut D W).card := by
          have := hinv_disj W hWne hWV₀
          simpa [hWR₂] using this
        rw [← arcInCut_sdiff_eq_of_dst_mem D A₀ W V₀ hA₀_dst hWV₀] at h2
        dsimp only [Rem]
        omega
      · exact hinv_meet W hWne hWV₀ hWR₂
  let Tight : Finset (Finset V) :=
    (univ : Finset (Finset V)).filter fun M =>
      ¬ Disjoint M V₀ ∧ (M \ V₀).Nonempty ∧ Disjoint M R₂ ∧ (arcInCut Rem M).card = 1
  by_cases hTne : Tight.Nonempty
  · obtain ⟨M, hMT, hMmin⟩ := Finset.exists_min_image Tight Finset.card hTne
    simp only [Tight, mem_filter, mem_univ, true_and] at hMT
    obtain ⟨hMV₀, hMdiff, hMR₂, hMcard⟩ := hMT
    have hdiff_R₂ : Disjoint (M \ V₀) R₂ := Finset.disjoint_of_subset_left sdiff_subset hMR₂
    have hdiff_V₀ : Disjoint (M \ V₀) V₀ := disjoint_sdiff_self_left
    have hdiff_in : 2 ≤ (arcInCut Rem (M \ V₀)).card := by
      rw [arcInCut_sdiff_eq_of_dst_mem D A₀ (M \ V₀) V₀ hA₀_dst hdiff_V₀]
      have := hinv_disj (M \ V₀) hMdiff hdiff_V₀
      simpa [hdiff_R₂] using this
    have hex_arc : (arcInCut Rem (M \ V₀) \ arcInCut Rem M).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨p, hp⟩ := hex_arc
    rw [mem_sdiff, arcInCut, arcInCut, mem_filter, mem_filter] at hp
    have hpR : p ∈ Rem := hp.1.1
    have hp2M : p.2 ∈ M := (mem_sdiff.mp hp.1.2.2).1
    have hp2nV : p.2 ∉ V₀ := (mem_sdiff.mp hp.1.2.2).2
    have hp1M : p.1 ∈ M := by
      by_contra h1
      exact hp.2 ⟨hpR, h1, hp2M⟩
    have hp1V : p.1 ∈ V₀ := by
      by_contra h1
      exact hp.1.2.1 (mem_sdiff.mpr ⟨hp1M, h1⟩)
    refine ⟨p, hpR, hp1V, hp2nV, htight_cond p hpR hp1V hp2nV ?_⟩
    intro X hXne hXV₀ hXR₂ hp1nX hp2X
    by_contra hlt
    push Not at hlt
    have hX1 : (arcInCut Rem X).card = 1 := by
      have hge := hinv_meet X hXne hXV₀ hXR₂
      dsimp only [Rem] at hlt ⊢
      omega
    have hsub := arcInCut_submodular Rem M X
    have hunion_ne : (M ∪ X).Nonempty := ⟨p.2, mem_union_left X hp2M⟩
    have hunion_V₀ : ¬ Disjoint (M ∪ X) V₀ := by
      intro hd
      exact hMV₀ (Finset.disjoint_of_subset_left subset_union_left hd)
    have hunion_R₂ : Disjoint (M ∪ X) R₂ := Finset.disjoint_union_left.mpr ⟨hMR₂, hXR₂⟩
    have hunion_ge : 1 ≤ (arcInCut Rem (M ∪ X)).card :=
      hinv_meet (M ∪ X) hunion_ne hunion_V₀ hunion_R₂
    have hinter_le : (arcInCut Rem (M ∩ X)).card ≤ 1 := by omega
    have hinter_ne : (M ∩ X).Nonempty := ⟨p.2, mem_inter.mpr ⟨hp2M, hp2X⟩⟩
    have hinter_R₂ : Disjoint (M ∩ X) R₂ := Finset.disjoint_of_subset_left inter_subset_left hMR₂
    have hinter_V₀ : ¬ Disjoint (M ∩ X) V₀ := by
      intro hd
      have h2 : 2 ≤ (arcInCut Rem (M ∩ X)).card := by
        rw [arcInCut_sdiff_eq_of_dst_mem D A₀ (M ∩ X) V₀ hA₀_dst hd]
        have := hinv_disj (M ∩ X) hinter_ne hd
        simpa [hinter_R₂] using this
      omega
    have hinter_ge : 1 ≤ (arcInCut Rem (M ∩ X)).card :=
      hinv_meet (M ∩ X) hinter_ne hinter_V₀ hinter_R₂
    have hinter_T : M ∩ X ∈ Tight := by
      simp only [Tight, mem_filter, mem_univ, true_and]
      refine ⟨hinter_V₀, ⟨p.2, mem_sdiff.mpr ⟨mem_inter.mpr ⟨hp2M, hp2X⟩, hp2nV⟩⟩,
        hinter_R₂, by omega⟩
    have hle := hMmin (M ∩ X) hinter_T
    have hlt_card : (M ∩ X).card < M.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq => by
        have : p.1 ∈ M ∩ X := heq.symm ▸ hp1M
        exact hp1nX (mem_inter.mp this).2⟩)
    omega
  · -- No tight set with M \ V₀ nonempty; pick any arc from V₀ to V₀ᶜ!
    have hne_c : V₀ᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact hV₀_lt (by rw [← Finset.compl_empty, ← h, compl_compl])
    have hcut_pos : 1 ≤ (arcInCut Rem V₀ᶜ).card := by
      rw [arcInCut_sdiff_eq_of_dst_mem D A₀ V₀ᶜ V₀ hA₀_dst disjoint_compl_left]
      have h := hinv_disj V₀ᶜ hne_c disjoint_compl_left
      split_ifs at h <;> omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (arcInCut Rem V₀ᶜ).card)
    rw [arcInCut, mem_filter] at hp
    have hpR : p ∈ Rem := hp.1
    have hp1V : p.1 ∈ V₀ := by simpa using hp.2.1
    have hp2nV : p.2 ∉ V₀ := Finset.mem_compl.mp hp.2.2
    refine ⟨p, hpR, hp1V, hp2nV, htight_cond p hpR hp1V hp2nV ?_⟩
    intro X hXne hXV₀ hXR₂ _ hp2X
    by_contra hlt
    push Not at hlt
    have hge := hinv_meet X hXne hXV₀ hXR₂
    have hXT : X ∈ Tight := by
      simp only [Tight, mem_filter, mem_univ, true_and]
      exact ⟨hXV₀, ⟨p.2, mem_sdiff.mpr ⟨hp2X, hp2nV⟩⟩, hXR₂, by dsimp only [Rem] at hlt ⊢; omega⟩
    exact hTne ⟨X, hXT⟩

/-- Structure bundling an acyclic spanning out-forest `B` rooted at `R` inside `D`. -/
private structure OutForest {V : Type} [DecidableEq V]
    (D : Finset (V × V)) (R : Finset V) where
  arcs : Finset (V × V)
  sub : arcs ⊆ D
  ord : V → ℕ
  acyclic : ∀ p ∈ arcs, ord p.1 < ord p.2
  dst_not_root : ∀ p ∈ arcs, p.2 ∉ R
  unique_in : ∀ p ∈ arcs, ∀ q ∈ arcs, p.2 = q.2 → p = q
  reach : ∀ v : V, ∃ r ∈ R, Relation.ReflTransGen (ofArcs arcs).Adj r v

/-- Every vertex reaches a leaf (vertex with no out-arc in `F.arcs`) of an acyclic `OutForest`. -/
private lemma outForest_reaches_leaf {V : Type} [Fintype V] [DecidableEq V]
    {D : Finset (V × V)} {R : Finset V} (F : OutForest D R) (v : V) :
    ∃ l : V, Relation.ReflTransGen (ofArcs F.arcs).Adj v l ∧
      ∀ w : V, (l, w) ∉ F.arcs := by
  classical
  let M : ℕ := (univ.sup F.ord) + 1
  have hle : ∀ u : V, F.ord u < M := fun u => Nat.lt_succ_of_le (Finset.le_sup (mem_univ u))
  have aux : ∀ k : ℕ, ∀ u : V, M - F.ord u ≤ k →
      ∃ l : V, Relation.ReflTransGen (ofArcs F.arcs).Adj u l ∧ ∀ w : V, (l, w) ∉ F.arcs := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have := hle u
      omega
    | succ k ih =>
      intro u hu
      by_cases hex : ∃ w : V, (u, w) ∈ F.arcs
      · obtain ⟨w, hw⟩ := hex
        have hlt : F.ord u < F.ord w := F.acyclic (u, w) hw
        have hw_lt : F.ord w < M := hle w
        obtain ⟨l, hwl, hl⟩ := ih w (by omega)
        exact ⟨l, Relation.ReflTransGen.head hw hwl, hl⟩
      · push Not at hex
        exact ⟨u, Relation.ReflTransGen.refl, hex⟩
  exact aux (M - F.ord v) v le_rfl

/-- Build an acyclic spanning out-forest `F` from `R` inside `D` whenever every nonempty `W`
disjoint from `R` has `1 ≤ (arcInCut D W).card`. -/
private lemma exists_outForest_of_inCut {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (R : Finset V)
    (hcut : ∀ W : Finset V, W.Nonempty → Disjoint W R → 1 ≤ (arcInCut D W).card) :
    Nonempty (OutForest D R) := by
  classical
  have aux : ∀ k : ℕ, ∀ (V₀ : Finset V) (A₀ : Finset (V × V)) (ord₀ : V → ℕ),
      (univ : Finset V).card - V₀.card ≤ k →
      R ⊆ V₀ → A₀ ⊆ D →
      (∀ p ∈ A₀, p.1 ∈ V₀ ∧ p.2 ∈ V₀) →
      (∀ p ∈ A₀, ord₀ p.1 < ord₀ p.2) →
      (∀ v ∈ V₀, ord₀ v < V₀.card) →
      (∀ p ∈ A₀, p.2 ∉ R) →
      (∀ p ∈ A₀, ∀ q ∈ A₀, p.2 = q.2 → p = q) →
      (∀ v ∈ V₀, ∃ r ∈ R, Relation.ReflTransGen (ofArcs A₀).Adj r v) →
      Nonempty (OutForest D R) := by
    intro k
    induction k with
    | zero =>
      intro V₀ A₀ ord₀ hk _ hsub _ hacyc _ hdst huniq hreach
      have hV₀ : V₀ = univ := Finset.eq_univ_of_card V₀ (by
        have hle := Finset.card_le_univ V₀
        rw [Finset.card_univ] at hk
        omega)
      exact ⟨⟨A₀, hsub, ord₀, hacyc, hdst, huniq, fun v => hreach v (hV₀ ▸ mem_univ v)⟩⟩
    | succ k ih =>
      intro V₀ A₀ ord₀ hk hRV hsub hmem hacyc hord hdst huniq hreach
      by_cases hV₀ : V₀ = univ
      · exact ⟨⟨A₀, hsub, ord₀, hacyc, hdst, huniq, fun v => hreach v (hV₀ ▸ mem_univ v)⟩⟩
      · have hne_c : V₀ᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          exact hV₀ (by rw [← Finset.compl_empty, ← h, compl_compl])
        have hdisj_R : Disjoint V₀ᶜ R :=
          Finset.disjoint_of_subset_right hRV disjoint_compl_left
        have hpos : 0 < (arcInCut D V₀ᶜ).card := Nat.lt_of_lt_of_le Nat.zero_lt_one (hcut V₀ᶜ hne_c hdisj_R)
        obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
        rw [arcInCut, mem_filter] at hp
        have hpD : p ∈ D := hp.1
        have hp1 : p.1 ∈ V₀ := by simpa using hp.2.1
        have hp2 : p.2 ∉ V₀ := Finset.mem_compl.mp hp.2.2
        let V₁ := insert p.2 V₀
        let A₁ := insert p A₀
        let ord₁ : V → ℕ := fun x => if x = p.2 then V₀.card else ord₀ x
        have hcard1 : V₁.card = V₀.card + 1 := Finset.card_insert_of_notMem hp2
        have hlt_univ : V₀.card < (univ : Finset V).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hV₀)
        refine ih V₁ A₁ ord₁ (by omega) (hRV.trans (subset_insert _ _))
          (insert_subset hpD hsub) ?_ ?_ ?_ ?_ ?_ ?_
        · intro q hq
          rcases mem_insert.mp hq with rfl | hq0
          · exact ⟨mem_insert_of_mem hp1, mem_insert_self _ _⟩
          · exact ⟨mem_insert_of_mem (hmem q hq0).1, mem_insert_of_mem (hmem q hq0).2⟩
        · intro q hq
          rcases mem_insert.mp hq with hqp | hq0
          · rw [hqp]
            have hne : p.1 ≠ p.2 := fun heq => hp2 (heq ▸ hp1)
            simp only [ord₁, if_neg hne, if_pos rfl]
            exact hord p.1 hp1
          · have h1ne : q.1 ≠ p.2 := fun heq => hp2 (heq ▸ (hmem q hq0).1)
            have h2ne : q.2 ≠ p.2 := fun heq => hp2 (heq ▸ (hmem q hq0).2)
            simp only [ord₁, if_neg h1ne, if_neg h2ne]
            exact hacyc q hq0
        · intro v hv
          rw [hcard1]
          rcases mem_insert.mp hv with rfl | hv0
          · simp [ord₁]
          · have hne : v ≠ p.2 := fun heq => hp2 (heq ▸ hv0)
            simp only [ord₁, if_neg hne]
            exact Nat.lt_succ_of_lt (hord v hv0)
        · intro q hq
          rcases mem_insert.mp hq with rfl | hq0
          · exact fun hr => hp2 (hRV hr)
          · exact hdst q hq0
        · intro q1 hq1 q2 hq2 heq
          rcases mem_insert.mp hq1 with rfl | h1 <;> rcases mem_insert.mp hq2 with rfl | h2
          · rfl
          · exact (hp2 (heq ▸ (hmem q2 h2).2)).elim
          · exact (hp2 (heq.symm ▸ (hmem q1 h1).2)).elim
          · exact huniq q1 h1 q2 h2 heq
        · intro v hv
          have hlift : ∀ {a b : V}, Relation.ReflTransGen (ofArcs A₀).Adj a b →
              Relation.ReflTransGen (ofArcs A₁).Adj a b := fun h => by
            induction h with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hbc ih' => exact ih'.tail (mem_insert_of_mem hbc)
          rcases mem_insert.mp hv with rfl | hv0
          · obtain ⟨r, hr, hrp1⟩ := hreach p.1 hp1
            exact ⟨r, hr, (hlift hrp1).tail (mem_insert_self p A₀)⟩
          · obtain ⟨r, hr, hrv⟩ := hreach v hv0
            exact ⟨r, hr, hlift hrv⟩
  by_cases hR0 : R = ∅
  · subst hR0
    have hemp : IsEmpty V := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      obtain ⟨v⟩ := hne
      have h1 := hcut univ ⟨v, mem_univ v⟩ (Finset.disjoint_empty_right univ)
      have h0 : arcInCut D univ = ∅ := by ext p; simp [arcInCut]
      rw [h0] at h1
      simp at h1
    exact ⟨⟨∅, empty_subset _, fun _ => 0, by simp, by simp, by simp, fun v => hemp.elim v⟩⟩
  · have hRpos : 0 < R.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hR0)
    exact aux ((univ : Finset V).card - R.card) R ∅ (fun _ => 0) le_rfl Subset.rfl (empty_subset _)
      (by simp) (by simp) (fun _ _ => hRpos) (by simp) (by simp)
      (fun v hv => ⟨v, hv, Relation.ReflTransGen.refl⟩)

/-- Generalized Lovász (1976) 2-Branching Theorem starting from an initial partial out-forest
`(V₀, A₀, ord₀)` rooted at `R₁ ⊆ V₀`. -/
private lemma lovasz_two_forests_init {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (R₁ R₂ V₀ : Finset V) (A₀ : Finset (V × V)) (ord₀ : V → ℕ)
    (hRV : R₁ ⊆ V₀)
    (hA₀_sub : A₀ ⊆ D)
    (hA₀_mem : ∀ p ∈ A₀, p.1 ∈ V₀ ∧ p.2 ∈ V₀)
    (hA₀_acyc : ∀ p ∈ A₀, ord₀ p.1 < ord₀ p.2)
    (hA₀_ord : ∀ v ∈ V₀, ord₀ v < V₀.card)
    (hA₀_dst : ∀ p ∈ A₀, p.2 ∉ R₁)
    (hA₀_uniq : ∀ p ∈ A₀, ∀ q ∈ A₀, p.2 = q.2 → p = q)
    (hA₀_reach : ∀ v ∈ V₀, ∃ r ∈ R₁, Relation.ReflTransGen (ofArcs A₀).Adj r v)
    (hinv_disj : ∀ W : Finset V, W.Nonempty → Disjoint W V₀ →
      2 ≤ (arcInCut D W).card + if Disjoint W R₂ then 0 else 1)
    (hinv_meet : ∀ W : Finset V, W.Nonempty → ¬ Disjoint W V₀ → Disjoint W R₂ →
      1 ≤ (arcInCut (D \ A₀) W).card) :
    ∃ (F₁ : OutForest D R₁) (F₂ : OutForest D R₂),
      A₀ ⊆ F₁.arcs ∧ Disjoint F₁.arcs F₂.arcs := by
  classical
  have buildB1 : ∀ k : ℕ, ∀ (V' : Finset V) (A' : Finset (V × V)) (ord' : V → ℕ),
      (univ : Finset V).card - V'.card ≤ k →
      R₁ ⊆ V' → A₀ ⊆ A' → A' ⊆ D →
      (∀ p ∈ A', p.1 ∈ V' ∧ p.2 ∈ V') →
      (∀ p ∈ A', ord' p.1 < ord' p.2) →
      (∀ v ∈ V', ord' v < V'.card) →
      (∀ p ∈ A', p.2 ∉ R₁) →
      (∀ p ∈ A', ∀ q ∈ A', p.2 = q.2 → p = q) →
      (∀ v ∈ V', ∃ r ∈ R₁, Relation.ReflTransGen (ofArcs A').Adj r v) →
      (∀ W : Finset V, W.Nonempty → Disjoint W V' →
        2 ≤ (arcInCut D W).card + if Disjoint W R₂ then 0 else 1) →
      (∀ W : Finset V, W.Nonempty → ¬ Disjoint W V' → Disjoint W R₂ →
        1 ≤ (arcInCut (D \ A') W).card) →
      ∃ F₁ : OutForest D R₁, A₀ ⊆ F₁.arcs ∧
        ∀ W : Finset V, W.Nonempty → Disjoint W R₂ → 1 ≤ (arcInCut (D \ F₁.arcs) W).card := by
    intro k
    induction k with
    | zero =>
      intro V' A' ord' hk _ hA₀A' hsub _ hacyc _ hdst huniq hreach _ hmeet
      have hV' : V' = univ := Finset.eq_univ_of_card V' (by
        have hle := Finset.card_le_univ V'
        rw [Finset.card_univ] at hk
        omega)
      refine ⟨⟨A', hsub, ord', hacyc, hdst, huniq, fun v => hreach v (hV' ▸ mem_univ v)⟩, hA₀A', ?_⟩
      intro W hWne hWR₂
      have hmeetW : ¬ Disjoint W V' := by
        rw [hV']
        intro hd
        obtain ⟨w, hw⟩ := hWne
        exact Finset.disjoint_left.mp hd hw (mem_univ w)
      exact hmeet W hWne hmeetW hWR₂
    | succ k ih =>
      intro V' A' ord' hk hRV' hA₀A' hsub hmem hacyc hord hdst huniq hreach hdisj hmeet
      by_cases hV' : V' = univ
      · refine ⟨⟨A', hsub, ord', hacyc, hdst, huniq, fun v => hreach v (hV' ▸ mem_univ v)⟩, hA₀A', ?_⟩
        intro W hWne hWR₂
        have hmeetW : ¬ Disjoint W V' := by
          rw [hV']; intro hd; obtain ⟨w, hw⟩ := hWne
          exact Finset.disjoint_left.mp hd hw (mem_univ w)
        exact hmeet W hWne hmeetW hWR₂
      · obtain ⟨p, hpR, hp1, hp2, hmeet_new⟩ := lovasz_step D A' V' R₂ hsub
          (fun q hq => (hmem q hq).2) hV' hdisj hmeet
        have hpD : p ∈ D := (mem_sdiff.mp hpR).1
        let V₁ := insert p.2 V'
        let A₁ := insert p A'
        let ord₁ : V → ℕ := fun x => if x = p.2 then V'.card else ord' x
        have hcard1 : V₁.card = V'.card + 1 := Finset.card_insert_of_notMem hp2
        have hlt_univ : V'.card < (univ : Finset V).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hV')
        refine ih V₁ A₁ ord₁ (by omega) (hRV'.trans (subset_insert _ _))
          (hA₀A'.trans (subset_insert _ _)) (insert_subset hpD hsub) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hmeet_new
        · intro q hq
          rcases mem_insert.mp hq with rfl | hq0
          · exact ⟨mem_insert_of_mem hp1, mem_insert_self _ _⟩
          · exact ⟨mem_insert_of_mem (hmem q hq0).1, mem_insert_of_mem (hmem q hq0).2⟩
        · intro q hq
          rcases mem_insert.mp hq with hqp | hq0
          · rw [hqp]
            have hne : p.1 ≠ p.2 := fun heq => hp2 (heq ▸ hp1)
            simp only [ord₁, if_neg hne, if_pos rfl]
            exact hord p.1 hp1
          · have h1ne : q.1 ≠ p.2 := fun heq => hp2 (heq ▸ (hmem q hq0).1)
            have h2ne : q.2 ≠ p.2 := fun heq => hp2 (heq ▸ (hmem q hq0).2)
            simp only [ord₁, if_neg h1ne, if_neg h2ne]
            exact hacyc q hq0
        · intro v hv
          rw [hcard1]
          rcases mem_insert.mp hv with rfl | hv0
          · simp [ord₁]
          · have hne : v ≠ p.2 := fun heq => hp2 (heq ▸ hv0)
            simp only [ord₁, if_neg hne]
            exact Nat.lt_succ_of_lt (hord v hv0)
        · intro q hq
          rcases mem_insert.mp hq with rfl | hq0
          · exact fun hr => hp2 (hRV' hr)
          · exact hdst q hq0
        · intro q1 hq1 q2 hq2 heq
          rcases mem_insert.mp hq1 with rfl | h1 <;> rcases mem_insert.mp hq2 with rfl | h2
          · rfl
          · exact (hp2 (heq ▸ (hmem q2 h2).2)).elim
          · exact (hp2 (heq.symm ▸ (hmem q1 h1).2)).elim
          · exact huniq q1 h1 q2 h2 heq
        · intro v hv
          have hlift : ∀ {a b : V}, Relation.ReflTransGen (ofArcs A').Adj a b →
              Relation.ReflTransGen (ofArcs A₁).Adj a b := fun h => by
            induction h with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hbc ih' => exact ih'.tail (mem_insert_of_mem hbc)
          rcases mem_insert.mp hv with rfl | hv0
          · obtain ⟨r, hr, hrp1⟩ := hreach p.1 hp1
            exact ⟨r, hr, (hlift hrp1).tail (mem_insert_self p A')⟩
          · obtain ⟨r, hr, hrv⟩ := hreach v hv0
            exact ⟨r, hr, hlift hrv⟩
        · intro W hWne hWV₁
          exact hdisj W hWne (Finset.disjoint_of_subset_right (subset_insert _ _) hWV₁)
  obtain ⟨F₁, hA₀F₁, hcut2⟩ := buildB1 ((univ : Finset V).card - V₀.card) V₀ A₀ ord₀ le_rfl
    hRV Subset.rfl hA₀_sub hA₀_mem hA₀_acyc hA₀_ord hA₀_dst hA₀_uniq hA₀_reach hinv_disj hinv_meet
  obtain ⟨F₂'⟩ := exists_outForest_of_inCut (D \ F₁.arcs) R₂ hcut2
  refine ⟨F₁, ⟨F₂'.arcs, F₂'.sub.trans sdiff_subset, F₂'.ord, F₂'.acyclic, F₂'.dst_not_root,
    F₂'.unique_in, F₂'.reach⟩, hA₀F₁, ?_⟩
  exact Finset.disjoint_of_subset_right F₂'.sub disjoint_sdiff_self_right

/-- Standard Generalized Lovász (1976) 2-Branching Theorem (starting from `A₀ = ∅, V₀ = R₁`). -/
private lemma lovasz_two_forests {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (R₁ R₂ : Finset V) (hR₁ : R₁.Nonempty)
    (hcond : ∀ W : Finset V, W.Nonempty →
      2 ≤ (arcInCut D W).card + (if Disjoint W R₁ then 0 else 1) + (if Disjoint W R₂ then 0 else 1)) :
    ∃ (F₁ : OutForest D R₁) (F₂ : OutForest D R₂), Disjoint F₁.arcs F₂.arcs := by
  classical
  have hpos : 0 < R₁.card := Finset.card_pos.mpr hR₁
  obtain ⟨F₁, F₂, _, hdisj⟩ := lovasz_two_forests_init D R₁ R₂ R₁ ∅ (fun _ => 0)
    Subset.rfl (empty_subset _) (by simp) (by simp) (fun _ _ => hpos)
    (by simp) (by simp) (fun v hv => ⟨v, hv, Relation.ReflTransGen.refl⟩)
    (fun W hWne hdisj1 => by have := hcond W hWne; simpa [hdisj1] using this)
    (fun W hWne hmeet1 hdisj2 => by
      have := hcond W hWne
      rw [sdiff_empty]
      simp only [hmeet1, hdisj2, ↓reduceIte] at this
      omega)
  exact ⟨F₁, F₂, hdisj⟩

/-! ### Section 3: Base Cases `n ≤ 5` -/

private lemma card_le_one_hasSAD {V : Type} [Fintype V] (G : Digraph V) (hn : Fintype.card V ≤ 1) :
    HasSAD G := by
  refine ⟨fun _ _ => 0, fun _ u v => ?_⟩
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn
  rw [Subsingleton.elim u v]

private lemma not_two_arc_strong_of_card_two_to_four {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (h2 : IsKArcStrong G 2)
    (hge : 2 ≤ Fintype.card V) (hle : Fintype.card V ≤ 4) : False := by
  have hid := tournament_outCut_identity hT (univ : Finset V)
  have hout0 : outCut G univ = ∅ := by ext p; simp [mem_outCut]
  rw [hout0, card_empty, card_univ] at hid
  have hsum : 2 * Fintype.card V ≤ ∑ v : V, outDeg G v := by
    calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
      _ ≤ ∑ v : V, outDeg G v := Finset.sum_le_sum fun v _ => two_le_outDeg hT h2 hge v
  have h4 : 4 * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1) := by omega
  have hle' : Fintype.card V * (Fintype.card V - 1) ≤ Fintype.card V * 3 :=
    Nat.mul_le_mul_left _ (by omega)
  omega

private lemma card_five_hasSAD {V : Type} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hT : IsTournament G) (h2 : IsKArcStrong G 2)
    (h5 : Fintype.card V = 5) : HasSAD G := by
  classical
  have hreg : ∀ v : V, outDeg G v = 2 := by
    have hid := tournament_outCut_identity hT (univ : Finset V)
    have hout0 : outCut G univ = ∅ := by ext p; simp [mem_outCut]
    rw [hout0, card_empty, card_univ, h5] at hid
    have hsum_eq : ∑ v : V, outDeg G v = 10 := by omega
    have hge : ∀ v : V, 2 ≤ outDeg G v := two_le_outDeg hT h2 (by omega)
    intro v
    by_contra hne
    have h3 : 3 ≤ outDeg G v := by have := hge v; omega
    have hrest : 8 ≤ ∑ u ∈ univ.erase v, outDeg G u := by
      calc 8 = ∑ _u ∈ univ.erase v, 2 := by
            rw [Finset.sum_const, card_erase_of_mem (mem_univ v), card_univ, h5]; rfl
        _ ≤ ∑ u ∈ univ.erase v, outDeg G u := Finset.sum_le_sum fun u _ => hge u
    have htot := Finset.add_sum_erase univ (outDeg G) (mem_univ v)
    omega
  have hreg_in : ∀ v : V, inDeg G v = 2 := fun v => by
    have h1 := outDeg_add_inDeg hT v
    have h2 := hreg v
    omega
  obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hout0 : (univ.filter (fun w => G.Adj v0 w)).card = 2 := by simpa [outDeg] using hreg v0
  obtain ⟨a, b, hab, hOut0⟩ := Finset.card_eq_two.mp hout0
  have hin0 : (univ.filter (fun w => G.Adj w v0)).card = 2 := by simpa [inDeg] using hreg_in v0
  obtain ⟨c, d, hcd, hIn0⟩ := Finset.card_eq_two.mp hin0
  have ha0m : a ∈ univ.filter (fun w => G.Adj v0 w) := by rw [hOut0]; simp
  have hb0m : b ∈ univ.filter (fun w => G.Adj v0 w) := by rw [hOut0]; simp
  have hc0m : c ∈ univ.filter (fun w => G.Adj w v0) := by rw [hIn0]; simp
  have hd0m : d ∈ univ.filter (fun w => G.Adj w v0) := by rw [hIn0]; simp
  have ha0 : G.Adj v0 a := (mem_filter.mp ha0m).2
  have hb0 : G.Adj v0 b := (mem_filter.mp hb0m).2
  have hc0 : G.Adj c v0 := (mem_filter.mp hc0m).2
  have hd0 : G.Adj d v0 := (mem_filter.mp hd0m).2
  -- Order (v1, v2) so v1 → v2, and (v3, v4) so v3 → v4
  obtain ⟨v1, v2, hv12, hv01, hv02⟩ : ∃ v1 v2 : V, G.Adj v1 v2 ∧ G.Adj v0 v1 ∧ G.Adj v0 v2 := by
    by_cases h : G.Adj a b
    · exact ⟨a, b, h, ha0, hb0⟩
    · exact ⟨b, a, (hT.2 b a hab.symm).mpr h, hb0, ha0⟩
  obtain ⟨v3, v4, hv34, hv30, hv40⟩ : ∃ v3 v4 : V, G.Adj v3 v4 ∧ G.Adj v3 v0 ∧ G.Adj v4 v0 := by
    by_cases h : G.Adj c d
    · exact ⟨c, d, h, hc0, hd0⟩
    · exact ⟨d, c, (hT.2 d c hcd.symm).mpr h, hd0, hc0⟩
  -- All 5 vertices v0, v1, v2, v3, v4 are distinct!
  have hne01 : v0 ≠ v1 := fun h => hT.1 v0 (h ▸ hv01)
  have hne02 : v0 ≠ v2 := fun h => hT.1 v0 (h ▸ hv02)
  have hne03 : v0 ≠ v3 := fun h => hT.1 v0 (h ▸ hv30)
  have hne04 : v0 ≠ v4 := fun h => hT.1 v0 (h ▸ hv40)
  have hne12 : v1 ≠ v2 := fun h => hT.1 v1 (h ▸ hv12)
  have hne34 : v3 ≠ v4 := fun h => hT.1 v3 (h ▸ hv34)
  have hne13 : v1 ≠ v3 := fun h => (hT.2 v0 v1 hne01).mp hv01 (h ▸ hv30)
  have hne14 : v1 ≠ v4 := fun h => (hT.2 v0 v1 hne01).mp hv01 (h ▸ hv40)
  have hne23 : v2 ≠ v3 := fun h => (hT.2 v0 v2 hne02).mp hv02 (h ▸ hv30)
  have hne24 : v2 ≠ v4 := fun h => (hT.2 v0 v2 hne02).mp hv02 (h ▸ hv40)
  -- Since V has 5 vertices, every vertex is in {v0, v1, v2, v3, v4}
  have hall : ∀ x : V, x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3 ∨ x = v4 := by
    let S : Finset V := {v0, v1, v2, v3, v4}
    have hScard : S.card = 5 := by
      simp [S, hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34]
    have hSu : S = univ := Finset.eq_univ_of_card S (by rw [hScard, h5])
    intro x
    have hx : x ∈ S := hSu ▸ mem_univ x
    simpa [S] using hx
  -- Determine remaining 4 arcs from outDeg = 2:
  -- v2 loses to v0 and v1, so v2 must beat both v3 and v4!
  have hv23 : G.Adj v2 v3 := by
    by_contra h
    have hsub : univ.filter (fun w => G.Adj v2 w) ⊆ {v4} := by
      intro w hw
      have hadj := (mem_filter.mp hw).2
      rcases hall w with hw0 | hw1 | hw2 | hw3 | hw4
      · exact ((hT.2 v0 v2 hne02).mp hv02 (hw0 ▸ hadj)).elim
      · exact ((hT.2 v1 v2 hne12).mp hv12 (hw1 ▸ hadj)).elim
      · exact (hT.1 v2 (hw2 ▸ hadj)).elim
      · exact (h (hw3 ▸ hadj)).elim
      · exact mem_singleton.mpr hw4
    have hc := Finset.card_le_card hsub
    rw [card_singleton] at hc
    have := hreg v2; unfold outDeg at this; omega
  have hv24 : G.Adj v2 v4 := by
    by_contra h
    have hsub : univ.filter (fun w => G.Adj v2 w) ⊆ {v3} := by
      intro w hw
      have hadj := (mem_filter.mp hw).2
      rcases hall w with hw0 | hw1 | hw2 | hw3 | hw4
      · exact ((hT.2 v0 v2 hne02).mp hv02 (hw0 ▸ hadj)).elim
      · exact ((hT.2 v1 v2 hne12).mp hv12 (hw1 ▸ hadj)).elim
      · exact (hT.1 v2 (hw2 ▸ hadj)).elim
      · exact mem_singleton.mpr hw3
      · exact (h (hw4 ▸ hadj)).elim
    have hc := Finset.card_le_card hsub
    rw [card_singleton] at hc
    have := hreg v2; unfold outDeg at this; omega
  -- v4 loses to v2 and v3, beats v0, so v4 must beat v1!
  have hv41 : G.Adj v4 v1 := by
    by_contra h
    have hsub : univ.filter (fun w => G.Adj v4 w) ⊆ {v0} := by
      intro w hw
      have hadj := (mem_filter.mp hw).2
      rcases hall w with hw0 | hw1 | hw2 | hw3 | hw4
      · exact mem_singleton.mpr hw0
      · exact (h (hw1 ▸ hadj)).elim
      · exact ((hT.2 v2 v4 hne24).mp hv24 (hw2 ▸ hadj)).elim
      · exact ((hT.2 v3 v4 hne34).mp hv34 (hw3 ▸ hadj)).elim
      · exact (hT.1 v4 (hw4 ▸ hadj)).elim
    have hc := Finset.card_le_card hsub
    rw [card_singleton] at hc
    have := hreg v4; unfold outDeg at this; omega
  -- v1 loses to v0 and v4, beats v2, so v1 must beat v3!
  have hv13 : G.Adj v1 v3 := by
    by_contra h
    have hsub : univ.filter (fun w => G.Adj v1 w) ⊆ {v2} := by
      intro w hw
      have hadj := (mem_filter.mp hw).2
      rcases hall w with hw0 | hw1 | hw2 | hw3 | hw4
      · exact ((hT.2 v0 v1 hne01).mp hv01 (hw0 ▸ hadj)).elim
      · exact (hT.1 v1 (hw1 ▸ hadj)).elim
      · exact mem_singleton.mpr hw2
      · exact (h (hw3 ▸ hadj)).elim
      · exact ((hT.2 v4 v1 hne14.symm).mp hv41 (hw4 ▸ hadj)).elim
    have hc := Finset.card_le_card hsub
    rw [card_singleton] at hc
    have := hreg v1; unfold outDeg at this; omega
  -- Two disjoint 5-cycles:
  -- C0 = v0 -> v1 -> v2 -> v3 -> v4 -> v0
  -- C1 = v0 -> v2 -> v4 -> v1 -> v3 -> v0
  let C0 : Finset (V × V) := {(v0, v1), (v1, v2), (v2, v3), (v3, v4), (v4, v0)}
  let C1 : Finset (V × V) := {(v0, v2), (v2, v4), (v4, v1), (v1, v3), (v3, v0)}
  refine hasSAD_of_disjoint_sets C0 C1 ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [C0, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [C1, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.disjoint_left]
    intro p hp0 hp1
    simp only [C0, C1, mem_insert, mem_singleton] at hp0 hp1
    rcases hp0 with rfl | rfl | rfl | rfl | rfl <;>
      rcases hp1 with h | h | h | h | h <;>
      cases h <;>
      first | exact hne01 rfl | exact hne02 rfl | exact hne03 rfl | exact hne04 rfl
            | exact hne12 rfl | exact hne13 rfl | exact hne14 rfl
            | exact hne23 rfl | exact hne24 rfl | exact hne34 rfl
  · -- C0 strong via hub v0
    have e01 : (ofArcs C0).Adj v0 v1 := by simp [ofArcs, C0]
    have e12 : (ofArcs C0).Adj v1 v2 := by simp [ofArcs, C0]
    have e23 : (ofArcs C0).Adj v2 v3 := by simp [ofArcs, C0]
    have e34 : (ofArcs C0).Adj v3 v4 := by simp [ofArcs, C0]
    have e40 : (ofArcs C0).Adj v4 v0 := by simp [ofArcs, C0]
    refine isStrong_of_hub v0 (fun x => ?_) (fun x => ?_)
    · rcases hall x with rfl | rfl | rfl | rfl | rfl
      · exact .refl
      · exact Relation.ReflTransGen.single e01
      · exact (Relation.ReflTransGen.single e01).tail e12
      · exact ((Relation.ReflTransGen.single e01).tail e12).tail e23
      · exact (((Relation.ReflTransGen.single e01).tail e12).tail e23).tail e34
    · rcases hall x with rfl | rfl | rfl | rfl | rfl
      · exact .refl
      · exact (((Relation.ReflTransGen.single e12).tail e23).tail e34).tail e40
      · exact ((Relation.ReflTransGen.single e23).tail e34).tail e40
      · exact (Relation.ReflTransGen.single e34).tail e40
      · exact Relation.ReflTransGen.single e40
  · -- C1 strong via hub v0
    have e02 : (ofArcs C1).Adj v0 v2 := by simp [ofArcs, C1]
    have e24 : (ofArcs C1).Adj v2 v4 := by simp [ofArcs, C1]
    have e41 : (ofArcs C1).Adj v4 v1 := by simp [ofArcs, C1]
    have e13 : (ofArcs C1).Adj v1 v3 := by simp [ofArcs, C1]
    have e30 : (ofArcs C1).Adj v3 v0 := by simp [ofArcs, C1]
    refine isStrong_of_hub v0 (fun x => ?_) (fun x => ?_)
    · rcases hall x with rfl | rfl | rfl | rfl | rfl
      · exact .refl
      · exact ((Relation.ReflTransGen.single e02).tail e24).tail e41
      · exact Relation.ReflTransGen.single e02
      · exact (((Relation.ReflTransGen.single e02).tail e24).tail e41).tail e13
      · exact (Relation.ReflTransGen.single e02).tail e24
    · rcases hall x with rfl | rfl | rfl | rfl | rfl
      · exact .refl
      · exact (Relation.ReflTransGen.single e13).tail e30
      · exact (((Relation.ReflTransGen.single e24).tail e41).tail e13).tail e30
      · exact Relation.ReflTransGen.single e30
      · exact ((Relation.ReflTransGen.single e41).tail e13).tail e30

/-! ### Section 4: Induced Arcs, Lifting, and Bipartite Splits -/

/-- Induced arc set of `G` on subset `X : Finset V`. -/
private noncomputable def indArcs {V : Type} [DecidableEq V]
    (G : Digraph V) (X : Finset V) : Finset (↥X × ↥X) := by
  classical
  exact (univ : Finset (↥X × ↥X)).filter (fun p => G.Adj p.1.val p.2.val)

private lemma mem_indArcs {V : Type} [DecidableEq V] {G : Digraph V} {X : Finset V}
    {p : ↥X × ↥X} : p ∈ indArcs G X ↔ G.Adj p.1.val p.2.val := by
  classical
  simp [indArcs]

/-- Lift arcs from `↥X × ↥X` to `V × V`. -/
private def liftArcs {V : Type} [DecidableEq V] {X : Finset V}
    (A : Finset (↥X × ↥X)) : Finset (V × V) :=
  A.image (fun p => (p.1.val, p.2.val))

/-- Lift reversed arcs from `↥X × ↥X` to `V × V`. -/
private def liftRevArcs {V : Type} [DecidableEq V] {X : Finset V}
    (A : Finset (↥X × ↥X)) : Finset (V × V) :=
  A.image (fun p => (p.2.val, p.1.val))

private lemma liftArcs_adj {V : Type} [DecidableEq V] {G : Digraph V} {X : Finset V}
    {A : Finset (↥X × ↥X)} (hA : A ⊆ indArcs G X) :
    ∀ p ∈ liftArcs A, G.Adj p.1 p.2 ∧ p.1 ∈ X ∧ p.2 ∈ X := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  exact ⟨mem_indArcs.mp (hA hq), q.1.property, q.2.property⟩

private lemma liftRevArcs_adj {V : Type} [DecidableEq V] {G : Digraph V} {X : Finset V}
    {A : Finset (↥X × ↥X)} (hA : A ⊆ indArcs (rev G) X) :
    ∀ p ∈ liftRevArcs A, G.Adj p.1 p.2 ∧ p.1 ∈ X ∧ p.2 ∈ X := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  exact ⟨mem_indArcs.mp (hA hq), q.2.property, q.1.property⟩

private lemma liftArcs_disjoint {V : Type} [DecidableEq V] {X : Finset V}
    {A B : Finset (↥X × ↥X)} (h : Disjoint A B) : Disjoint (liftArcs A) (liftArcs B) := by
  rw [Finset.disjoint_left]
  intro p hpA hpB
  obtain ⟨q1, hq1, rfl⟩ := mem_image.mp hpA
  obtain ⟨q2, hq2, hEq⟩ := mem_image.mp hpB
  have hq : q2 = q1 := Prod.ext (Subtype.ext (Prod.mk.inj hEq).1) (Subtype.ext (Prod.mk.inj hEq).2)
  exact Finset.disjoint_left.mp h hq1 (hq ▸ hq2)

private lemma liftRevArcs_disjoint {V : Type} [DecidableEq V] {X : Finset V}
    {A B : Finset (↥X × ↥X)} (h : Disjoint A B) : Disjoint (liftRevArcs A) (liftRevArcs B) := by
  rw [Finset.disjoint_left]
  intro p hpA hpB
  obtain ⟨q1, hq1, rfl⟩ := mem_image.mp hpA
  obtain ⟨q2, hq2, hEq⟩ := mem_image.mp hpB
  have hq : q2 = q1 := Prod.ext (Subtype.ext (Prod.mk.inj hEq).2) (Subtype.ext (Prod.mk.inj hEq).1)
  exact Finset.disjoint_left.mp h hq1 (hq ▸ hq2)

private lemma liftArcs_reach {V : Type} [DecidableEq V] {X : Finset V}
    {A : Finset (↥X × ↥X)} {C : Finset (V × V)} (hsub : liftArcs A ⊆ C)
    {a b : ↥X} (h : Relation.ReflTransGen (ofArcs A).Adj a b) :
    Relation.ReflTransGen (ofArcs C).Adj a.val b.val := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact ih.tail (hsub (mem_image.mpr ⟨(_, _), hbc, rfl⟩))

private lemma liftRevArcs_reach {V : Type} [DecidableEq V] {X : Finset V}
    {A : Finset (↥X × ↥X)} {C : Finset (V × V)} (hsub : liftRevArcs A ⊆ C)
    {a b : ↥X} (h : Relation.ReflTransGen (ofArcs A).Adj a b) :
    Relation.ReflTransGen (ofArcs C).Adj b.val a.val := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head (hsub (mem_image.mpr ⟨(_, _), hbc, rfl⟩)) ih

open scoped Classical in
/-- Cardinality of `arcInCut (indArcs G X) W` equals arcs from `X \ W_V` into `W_V`. -/
private lemma card_arcInCut_indArcs {V : Type} [DecidableEq V] (G : Digraph V) (X : Finset V)
    (W : Finset ↥X) :
    (arcInCut (indArcs G X) W).card =
      (((X \ W.image Subtype.val) ×ˢ W.image Subtype.val).filter (fun p : V × V => G.Adj p.1 p.2)).card := by
  classical
  refine Finset.card_bij (fun (p : ↥X × ↥X) _ => (p.1.val, p.2.val)) ?_ ?_ ?_
  · intro p hp
    rw [arcInCut, mem_filter] at hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨p.1.property, ?_⟩,
      mem_image.mpr ⟨p.2, hp.2.2, rfl⟩⟩, mem_indArcs.mp hp.1⟩
    intro hmem
    obtain ⟨q, hqW, hqv⟩ := mem_image.mp hmem
    exact hp.2.1 ((Subtype.ext hqv : q = p.1) ▸ hqW)
  · intro p1 _ p2 _ hEq
    exact Prod.ext (Subtype.ext (Prod.mk.inj hEq).1) (Subtype.ext (Prod.mk.inj hEq).2)
  · intro p hp
    rw [mem_filter, mem_product, mem_sdiff] at hp
    obtain ⟨q2, hq2W, hq2v⟩ := mem_image.mp hp.1.2
    let q1 : ↥X := ⟨p.1, hp.1.1.1⟩
    refine ⟨(q1, q2), ?_, Prod.ext rfl hq2v⟩
    rw [arcInCut, mem_filter]
    refine ⟨mem_indArcs.mpr (hq2v.symm ▸ hp.2), ?_, hq2W⟩
    intro hq1W
    exact hp.1.1.2 (mem_image.mpr ⟨q1, hq1W, rfl⟩)

/-- Bipartite split of full `X ×ˢ Y` (`|X| ≥ 2, |Y| ≥ 2`) into two disjoint edge-covers. -/
private lemma bipartite_split_full {V : Type} [DecidableEq V] (X Y : Finset V)
    (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card) :
    ∃ F0 F1 : Finset (V × V),
      F0 ⊆ X ×ˢ Y ∧ F1 ⊆ X ×ˢ Y ∧ Disjoint F0 F1 ∧
      (∀ x ∈ X, (∃ y ∈ Y, (x, y) ∈ F0) ∧ (∃ y ∈ Y, (x, y) ∈ F1)) ∧
      (∀ y ∈ Y, (∃ x ∈ X, (x, y) ∈ F0) ∧ (∃ x ∈ X, (x, y) ∈ F1)) := by
  classical
  obtain ⟨x0, hx0, x1, hx1, hxne⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
  obtain ⟨y0, hy0, y1, hy1, hyne⟩ := Finset.one_lt_card.mp (by omega : 1 < Y.card)
  let F0 : Finset (V × V) := (X ×ˢ Y).filter (fun p => p.1 = x0 ↔ p.2 = y0)
  let F1 : Finset (V × V) := (X ×ˢ Y) \ F0
  refine ⟨F0, F1, filter_subset _ _, sdiff_subset, disjoint_sdiff_self_right, ?_, ?_⟩
  · intro x hx
    by_cases h : x = x0
    · subst h
      exact ⟨⟨y0, hy0, mem_filter.mpr ⟨mem_product.mpr ⟨hx0, hy0⟩, by simp⟩⟩,
        ⟨y1, hy1, mem_sdiff.mpr ⟨mem_product.mpr ⟨hx0, hy1⟩, fun hf => by
          have := (mem_filter.mp hf).2; exact hyne.symm (this.mp rfl)⟩⟩⟩
    · exact ⟨⟨y1, hy1, mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy1⟩, by simp [h, hyne.symm]⟩⟩,
        ⟨y0, hy0, mem_sdiff.mpr ⟨mem_product.mpr ⟨hx, hy0⟩, fun hf => by
          have := (mem_filter.mp hf).2; exact h (this.mpr rfl)⟩⟩⟩
  · intro y hy
    by_cases h : y = y0
    · subst h
      exact ⟨⟨x0, hx0, mem_filter.mpr ⟨mem_product.mpr ⟨hx0, hy0⟩, by simp⟩⟩,
        ⟨x1, hx1, mem_sdiff.mpr ⟨mem_product.mpr ⟨hx1, hy0⟩, fun hf => by
          have := (mem_filter.mp hf).2; exact hxne.symm (this.mpr rfl)⟩⟩⟩
    · exact ⟨⟨x1, hx1, mem_filter.mpr ⟨mem_product.mpr ⟨hx1, hy⟩, by simp [hxne.symm, h]⟩⟩,
        ⟨x0, hx0, mem_sdiff.mpr ⟨mem_product.mpr ⟨hx0, hy⟩, fun hf => by
          have := (mem_filter.mp hf).2; exact h (this.mp rfl)⟩⟩⟩

/-- Bipartite split of `(T ×ˢ S)` avoiding two disjoint forbidden pairs `(t1, s1)` and `(t2, s2)`
when `|T| ≥ 3` and `|S| ≥ 3`. -/
private lemma bipartite_split_minus_two {V : Type} [DecidableEq V] (T S : Finset V)
    (t1 t2 s1 s2 : V) (ht1 : t1 ∈ T) (ht2 : t2 ∈ T) (htne : t1 ≠ t2)
    (hs1 : s1 ∈ S) (hs2 : s2 ∈ S) (hsne : s1 ≠ s2)
    (hT : 3 ≤ T.card) (hS : 3 ≤ S.card) :
    ∃ F0 F1 : Finset (V × V),
      F0 ⊆ T ×ˢ S ∧ F1 ⊆ T ×ˢ S ∧ Disjoint F0 F1 ∧
      (∀ p ∈ F0, p ≠ (t1, s1) ∧ p ≠ (t2, s2)) ∧
      (∀ p ∈ F1, p ≠ (t1, s1) ∧ p ≠ (t2, s2)) ∧
      (∀ t ∈ T, (∃ s ∈ S, (t, s) ∈ F0) ∧ (∃ s ∈ S, (t, s) ∈ F1)) ∧
      (∀ s ∈ S, (∃ t ∈ T, (t, s) ∈ F0) ∧ (∃ t ∈ T, (t, s) ∈ F1)) := by
  classical
  have hT3 : (T \ {t1, t2}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hsub : T ⊆ {t1, t2} := Finset.sdiff_eq_empty_iff_subset.mp he
    have hc := (Finset.card_le_card hsub).trans (Finset.card_le_two)
    omega
  have hS3 : (S \ {s1, s2}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hsub : S ⊆ {s1, s2} := Finset.sdiff_eq_empty_iff_subset.mp he
    have hc := (Finset.card_le_card hsub).trans (Finset.card_le_two)
    omega
  obtain ⟨t3, ht3m⟩ := hT3
  obtain ⟨s3, hs3m⟩ := hS3
  have ht3 : t3 ∈ T := (mem_sdiff.mp ht3m).1
  have ht31 : t3 ≠ t1 := fun h => (mem_sdiff.mp ht3m).2 (by simp [h])
  have ht32 : t3 ≠ t2 := fun h => (mem_sdiff.mp ht3m).2 (by simp [h])
  have hs3 : s3 ∈ S := (mem_sdiff.mp hs3m).1
  have hs31 : s3 ≠ s1 := fun h => (mem_sdiff.mp hs3m).2 (by simp [h])
  have hs32 : s3 ≠ s2 := fun h => (mem_sdiff.mp hs3m).2 (by simp [h])
  let Trest := T \ {t1, t2, t3}
  let Srest := S \ {s1, s2, s3}
  let F0 : Finset (V × V) :=
    {(t1, s2), (t2, s3), (t3, s1)} ∪ (Trest.image (fun t => (t, s1))) ∪ (Srest.image (fun s => (t1, s)))
  let F1 : Finset (V × V) :=
    {(t1, s3), (t2, s1), (t3, s2)} ∪ (Trest.image (fun t => (t, s2))) ∪ (Srest.image (fun s => (t2, s)))
  have hF0sub : F0 ⊆ T ×ˢ S := by
    intro p hp
    simp only [F0, mem_union, mem_insert, mem_singleton, mem_image, Trest, Srest, mem_sdiff] at hp
    rcases hp with ((rfl | rfl | rfl) | ⟨t, ⟨ht, _⟩, rfl⟩) | ⟨s, ⟨hs, _⟩, rfl⟩
    · exact mem_product.mpr ⟨ht1, hs2⟩
    · exact mem_product.mpr ⟨ht2, hs3⟩
    · exact mem_product.mpr ⟨ht3, hs1⟩
    · exact mem_product.mpr ⟨ht, hs1⟩
    · exact mem_product.mpr ⟨ht1, hs⟩
  have hF1sub : F1 ⊆ T ×ˢ S := by
    intro p hp
    simp only [F1, mem_union, mem_insert, mem_singleton, mem_image, Trest, Srest, mem_sdiff] at hp
    rcases hp with ((rfl | rfl | rfl) | ⟨t, ⟨ht, _⟩, rfl⟩) | ⟨s, ⟨hs, _⟩, rfl⟩
    · exact mem_product.mpr ⟨ht1, hs3⟩
    · exact mem_product.mpr ⟨ht2, hs1⟩
    · exact mem_product.mpr ⟨ht3, hs2⟩
    · exact mem_product.mpr ⟨ht, hs2⟩
    · exact mem_product.mpr ⟨ht2, hs⟩
  have hdisj : Disjoint F0 F1 := by
    rw [Finset.disjoint_left]
    intro p hp0 hp1
    simp only [F0, F1, mem_union, mem_insert, mem_singleton, mem_image, Trest, Srest, mem_sdiff] at hp0 hp1
    rcases hp0 with ((rfl | rfl | rfl) | ⟨t, ⟨_, htno⟩, rfl⟩) | ⟨s, ⟨_, hsno⟩, rfl⟩ <;>
      rcases hp1 with ((h | h | h) | ⟨t', ⟨_, ht'no⟩, h⟩) | ⟨s', ⟨_, hs'no⟩, h⟩ <;>
      cases h
    all_goals first
      | exact htne rfl | exact htne.symm rfl | exact ht31 rfl | exact ht31.symm rfl
      | exact ht32 rfl | exact ht32.symm rfl
      | exact hsne rfl | exact hsne.symm rfl | exact hs31 rfl | exact hs31.symm rfl
      | exact hs32 rfl | exact hs32.symm rfl
      | exact htno (by simp) | exact ht'no (by simp) | exact hsno (by simp) | exact hs'no (by simp)
  have hF0av : ∀ p ∈ F0, p ≠ (t1, s1) ∧ p ≠ (t2, s2) := by
    intro p hp
    simp only [F0, mem_union, mem_insert, mem_singleton, mem_image, Trest, Srest, mem_sdiff] at hp
    rcases hp with ((rfl | rfl | rfl) | ⟨t, ⟨_, htno⟩, rfl⟩) | ⟨s, ⟨_, hsno⟩, rfl⟩
    · exact ⟨fun h => hsne.symm (Prod.mk.inj h).2, fun h => htne (Prod.mk.inj h).1⟩
    · exact ⟨fun h => htne.symm (Prod.mk.inj h).1, fun h => hs32 (Prod.mk.inj h).2⟩
    · exact ⟨fun h => ht31 (Prod.mk.inj h).1, fun h => ht32 (Prod.mk.inj h).1⟩
    · exact ⟨fun h => htno (by simp [(Prod.mk.inj h).1]), fun h => htno (by simp [(Prod.mk.inj h).1])⟩
    · exact ⟨fun h => hsno (by simp [(Prod.mk.inj h).2]), fun h => htne (Prod.mk.inj h).1⟩
  have hF1av : ∀ p ∈ F1, p ≠ (t1, s1) ∧ p ≠ (t2, s2) := by
    intro p hp
    simp only [F1, mem_union, mem_insert, mem_singleton, mem_image, Trest, Srest, mem_sdiff] at hp
    rcases hp with ((rfl | rfl | rfl) | ⟨t, ⟨_, htno⟩, rfl⟩) | ⟨s, ⟨_, hsno⟩, rfl⟩
    · exact ⟨fun h => hs31 (Prod.mk.inj h).2, fun h => htne (Prod.mk.inj h).1⟩
    · exact ⟨fun h => htne.symm (Prod.mk.inj h).1, fun h => hsne (Prod.mk.inj h).2⟩
    · exact ⟨fun h => ht31 (Prod.mk.inj h).1, fun h => ht32 (Prod.mk.inj h).1⟩
    · exact ⟨fun h => htno (by simp [(Prod.mk.inj h).1]), fun h => htno (by simp [(Prod.mk.inj h).1])⟩
    · exact ⟨fun h => htne.symm (Prod.mk.inj h).1, fun h => hsno (by simp [(Prod.mk.inj h).2])⟩
  refine ⟨F0, F1, hF0sub, hF1sub, hdisj, hF0av, hF1av, ?_, ?_⟩
  · intro t ht
    by_cases h1 : t = t1
    · subst h1
      exact ⟨⟨s2, hs2, by simp [F0]⟩, ⟨s3, hs3, by simp [F1]⟩⟩
    · by_cases h2 : t = t2
      · subst h2
        exact ⟨⟨s3, hs3, by simp [F0]⟩, ⟨s1, hs1, by simp [F1]⟩⟩
      · by_cases h3 : t = t3
        · subst h3
          exact ⟨⟨s1, hs1, by simp [F0]⟩, ⟨s2, hs2, by simp [F1]⟩⟩
        · have htR : t ∈ Trest := mem_sdiff.mpr ⟨ht, by simp [h1, h2, h3]⟩
          exact ⟨⟨s1, hs1, by simp [F0, htR]⟩, ⟨s2, hs2, by simp [F1, htR]⟩⟩
  · intro s hs
    by_cases h1 : s = s1
    · subst h1
      exact ⟨⟨t3, ht3, by simp [F0]⟩, ⟨t2, ht2, by simp [F1]⟩⟩
    · by_cases h2 : s = s2
      · subst h2
        exact ⟨⟨t1, ht1, by simp [F0]⟩, ⟨t3, ht3, by simp [F1]⟩⟩
      · by_cases h3 : s = s3
        · subst h3
          exact ⟨⟨t2, ht2, by simp [F0]⟩, ⟨t1, ht1, by simp [F1]⟩⟩
        · have hsR : s ∈ Srest := mem_sdiff.mpr ⟨hs, by simp [h1, h2, h3]⟩
          exact ⟨⟨t1, ht1, by simp [F0, hsR]⟩, ⟨t2, ht2, by simp [F1, hsR]⟩⟩

/-- Bipartite split for Case 5: `(Y ×ˢ X)` avoiding `(y0, x0)` and placing BOTH `(y0, p0)` and
`(q0, x0)` inside `F0`, when `|Y| ≥ 3`, `|X| ≥ 3`, `q0 ≠ y0`, `p0 ≠ x0`. -/
private lemma bipartite_split_case5 {V : Type} [DecidableEq V] (Y X : Finset V)
    (y0 q0 x0 p0 : V) (hy0 : y0 ∈ Y) (hq0 : q0 ∈ Y) (hqne : q0 ≠ y0)
    (hx0 : x0 ∈ X) (hp0 : p0 ∈ X) (hpne : p0 ≠ x0)
    (hY : 3 ≤ Y.card) (hX : 3 ≤ X.card) :
    ∃ F0 F1 : Finset (V × V),
      F0 ⊆ Y ×ˢ X ∧ F1 ⊆ Y ×ˢ X ∧ Disjoint F0 F1 ∧
      (y0, p0) ∈ F0 ∧ (q0, x0) ∈ F0 ∧
      (∀ p ∈ F0, p ≠ (y0, x0)) ∧ (∀ p ∈ F1, p ≠ (y0, x0)) ∧
      (∀ y ∈ Y, (∃ x ∈ X, (y, x) ∈ F0) ∧ (∃ x ∈ X, (y, x) ∈ F1)) ∧
      (∀ x ∈ X, (∃ y ∈ Y, (y, x) ∈ F0) ∧ (∃ y ∈ Y, (y, x) ∈ F1)) := by
  classical
  have hY3 : (Y \ {y0, q0}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hc := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he)).trans Finset.card_le_two
    omega
  have hX3 : (X \ {x0, p0}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hc := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he)).trans Finset.card_le_two
    omega
  obtain ⟨y2, hy2m⟩ := hY3
  obtain ⟨x2, hx2m⟩ := hX3
  have hy2 : y2 ∈ Y := (mem_sdiff.mp hy2m).1
  have hy20 : y2 ≠ y0 := fun h => (mem_sdiff.mp hy2m).2 (by simp [h])
  have hy2q : y2 ≠ q0 := fun h => (mem_sdiff.mp hy2m).2 (by simp [h])
  have hx2 : x2 ∈ X := (mem_sdiff.mp hx2m).1
  have hx20 : x2 ≠ x0 := fun h => (mem_sdiff.mp hx2m).2 (by simp [h])
  have hx2p : x2 ≠ p0 := fun h => (mem_sdiff.mp hx2m).2 (by simp [h])
  let Yrest := Y \ {y0, q0, y2}
  let Xrest := X \ {x0, p0, x2}
  let F0 : Finset (V × V) :=
    {(y0, p0), (q0, x0), (y2, x2)} ∪ (Yrest.image (fun y => (y, x2))) ∪ (Xrest.image (fun x => (y2, x)))
  let F1 : Finset (V × V) :=
    {(y0, x2), (q0, p0), (y2, x0)} ∪ (Yrest.image (fun y => (y, x0))) ∪ (Xrest.image (fun x => (q0, x)))
  have hF0sub : F0 ⊆ Y ×ˢ X := by
    intro p hp
    simp only [F0, mem_union, mem_insert, mem_singleton, mem_image, Yrest, Xrest, mem_sdiff] at hp
    rcases hp with ((rfl | rfl | rfl) | ⟨y, ⟨hy, _⟩, rfl⟩) | ⟨x, ⟨hx, _⟩, rfl⟩
    · exact mem_product.mpr ⟨hy0, hp0⟩
    · exact mem_product.mpr ⟨hq0, hx0⟩
    · exact mem_product.mpr ⟨hy2, hx2⟩
    · exact mem_product.mpr ⟨hy, hx2⟩
    · exact mem_product.mpr ⟨hy2, hx⟩
  have hF1sub : F1 ⊆ Y ×ˢ X := by
    intro p hp
    simp only [F1, mem_union, mem_insert, mem_singleton, mem_image, Yrest, Xrest, mem_sdiff] at hp
    rcases hp with ((rfl | rfl | rfl) | ⟨y, ⟨hy, _⟩, rfl⟩) | ⟨x, ⟨hx, _⟩, rfl⟩
    · exact mem_product.mpr ⟨hy0, hx2⟩
    · exact mem_product.mpr ⟨hq0, hp0⟩
    · exact mem_product.mpr ⟨hy2, hx0⟩
    · exact mem_product.mpr ⟨hy, hx0⟩
    · exact mem_product.mpr ⟨hq0, hx⟩
  have hdisj : Disjoint F0 F1 := by
    rw [Finset.disjoint_left]
    intro p hp0' hp1'
    simp only [F0, F1, mem_union, mem_insert, mem_singleton, mem_image, Yrest, Xrest, mem_sdiff] at hp0' hp1'
    rcases hp0' with ((rfl | rfl | rfl) | ⟨y, ⟨_, hyno⟩, rfl⟩) | ⟨x, ⟨_, hxno⟩, rfl⟩ <;>
      rcases hp1' with ((h | h | h) | ⟨y', ⟨_, hy'no⟩, h⟩) | ⟨x', ⟨_, hx'no⟩, h⟩ <;>
      cases h
    all_goals first
      | exact hqne rfl | exact hqne.symm rfl | exact hy20 rfl | exact hy20.symm rfl
      | exact hy2q rfl | exact hy2q.symm rfl
      | exact hpne rfl | exact hpne.symm rfl | exact hx20 rfl | exact hx20.symm rfl
      | exact hx2p rfl | exact hx2p.symm rfl
      | exact hyno (by simp) | exact hy'no (by simp) | exact hxno (by simp) | exact hx'no (by simp)
  have hF0av : ∀ p ∈ F0, p ≠ (y0, x0) := by
    intro p hp
    simp only [F0, mem_union, mem_insert, mem_singleton, mem_image, Yrest, Xrest, mem_sdiff] at hp
    rcases hp with ((rfl | rfl | rfl) | ⟨y, ⟨_, hyno⟩, rfl⟩) | ⟨x, ⟨_, hxno⟩, rfl⟩
    · exact fun h => hpne (Prod.mk.inj h).2
    · exact fun h => hqne (Prod.mk.inj h).1
    · exact fun h => hy20 (Prod.mk.inj h).1
    · exact fun h => hyno (by simp [(Prod.mk.inj h).1])
    · exact fun h => hy20 (Prod.mk.inj h).1
  have hF1av : ∀ p ∈ F1, p ≠ (y0, x0) := by
    intro p hp
    simp only [F1, mem_union, mem_insert, mem_singleton, mem_image, Yrest, Xrest, mem_sdiff] at hp
    rcases hp with ((rfl | rfl | rfl) | ⟨y, ⟨_, hyno⟩, rfl⟩) | ⟨x, ⟨_, hxno⟩, rfl⟩
    · exact fun h => hx20 (Prod.mk.inj h).2
    · exact fun h => hqne (Prod.mk.inj h).1
    · exact fun h => hy20 (Prod.mk.inj h).1
    · exact fun h => hyno (by simp [(Prod.mk.inj h).1])
    · exact fun h => hqne (Prod.mk.inj h).1
  refine ⟨F0, F1, hF0sub, hF1sub, hdisj, by simp [F0], by simp [F0], hF0av, hF1av, ?_, ?_⟩
  · intro y hy
    by_cases h1 : y = y0
    · subst h1; exact ⟨⟨p0, hp0, by simp [F0]⟩, ⟨x2, hx2, by simp [F1]⟩⟩
    · by_cases h2 : y = q0
      · subst h2; exact ⟨⟨x0, hx0, by simp [F0]⟩, ⟨p0, hp0, by simp [F1]⟩⟩
      · by_cases h3 : y = y2
        · subst h3; exact ⟨⟨x2, hx2, by simp [F0]⟩, ⟨x0, hx0, by simp [F1]⟩⟩
        · have hyR : y ∈ Yrest := mem_sdiff.mpr ⟨hy, by simp [h1, h2, h3]⟩
          exact ⟨⟨x2, hx2, by simp [F0, hyR]⟩, ⟨x0, hx0, by simp [F1, hyR]⟩⟩
  · intro x hx
    by_cases h1 : x = x0
    · subst h1; exact ⟨⟨q0, hq0, by simp [F0]⟩, ⟨y2, hy2, by simp [F1]⟩⟩
    · by_cases h2 : x = p0
      · subst h2; exact ⟨⟨y0, hy0, by simp [F0]⟩, ⟨q0, hq0, by simp [F1]⟩⟩
      · by_cases h3 : x = x2
        · subst h3; exact ⟨⟨y2, hy2, by simp [F0]⟩, ⟨y0, hy0, by simp [F1]⟩⟩
        · have hxR : x ∈ Xrest := mem_sdiff.mpr ⟨hx, by simp [h1, h2, h3]⟩
          exact ⟨⟨y2, hy2, by simp [F0, hxR]⟩, ⟨q0, hq0, by simp [F1, hxR]⟩⟩

/-! ### Section 5: Cases 1, 2, 3 -/

/-- Case 1: if `G - v` has a strong arc decomposition and `G` is 2-arc-strong, then `G` has one. -/
private lemma case1_attach_vertex {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) (h2 : IsKArcStrong G 2) (hn : 2 ≤ Fintype.card V) (v : V)
    (hsub : HasSAD ({ Adj := fun a b : {w : V // w ≠ v} => G.Adj a.val b.val } : Digraph {w : V // w ≠ v})) :
    HasSAD G := by
  classical
  rcases hsub with ⟨col', hcol'⟩
  have hout2 : 2 ≤ (univ.filter (fun w => G.Adj v w)).card := two_le_outDeg hT h2 hn v
  have hin2 : 2 ≤ (univ.filter (fun w => G.Adj w v)).card := two_le_inDeg hT h2 hn v
  obtain ⟨a0, ha0m, a1, ha1m, hane⟩ := Finset.one_lt_card.mp (by omega : 1 < (univ.filter (fun w => G.Adj v w)).card)
  obtain ⟨b0, hb0m, b1, hb1m, hbne⟩ := Finset.one_lt_card.mp (by omega : 1 < (univ.filter (fun w => G.Adj w v)).card)
  have ha0 : G.Adj v a0 := (mem_filter.mp ha0m).2
  have ha1 : G.Adj v a1 := (mem_filter.mp ha1m).2
  have hb0 : G.Adj b0 v := (mem_filter.mp hb0m).2
  have hb1 : G.Adj b1 v := (mem_filter.mp hb1m).2
  have ha0ne : a0 ≠ v := fun h => hT.1 v (h ▸ ha0)
  have ha1ne : a1 ≠ v := fun h => hT.1 v (h ▸ ha1)
  have hb0ne : b0 ≠ v := fun h => hT.1 v (h ▸ hb0)
  have hb1ne : b1 ≠ v := fun h => hT.1 v (h ▸ hb1)
  let col : V → V → Fin 2 := fun x y =>
    if hx : x = v then (if y = a0 then 0 else 1)
    else if hy : y = v then (if x = b0 then 0 else 1)
    else col' ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨col, fun i => ?_⟩
  have hlift : ∀ (x y : {w : V // w ≠ v}),
      Relation.ReflTransGen (fun p q : V => G.Adj p q ∧ col p q = i) x.val y.val := by
    intro x y
    have h := hcol' i x y
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      refine ih.tail ⟨hbc.1, ?_⟩
      simp only [col, dif_neg b.property, dif_neg c.property]
      exact hbc.2
  have hreach_v : ∀ x : V, Relation.ReflTransGen (fun p q => G.Adj p q ∧ col p q = i) v x := by
    intro x
    by_cases hxv : x = v
    · subst hxv; exact .refl
    · fin_cases i
      · have h0 : G.Adj v a0 ∧ col v a0 = 0 := ⟨ha0, by simp [col]⟩
        exact Relation.ReflTransGen.head h0 (hlift ⟨a0, ha0ne⟩ ⟨x, hxv⟩)
      · have h1 : G.Adj v a1 ∧ col v a1 = 1 := ⟨ha1, by simp [col, hane.symm]⟩
        exact Relation.ReflTransGen.head h1 (hlift ⟨a1, ha1ne⟩ ⟨x, hxv⟩)
  have hto_v : ∀ x : V, Relation.ReflTransGen (fun p q => G.Adj p q ∧ col p q = i) x v := by
    intro x
    by_cases hxv : x = v
    · subst hxv; exact .refl
    · fin_cases i
      · have h0 : G.Adj b0 v ∧ col b0 v = 0 := ⟨hb0, by simp [col, hb0ne]⟩
        exact (hlift ⟨x, hxv⟩ ⟨b0, hb0ne⟩).tail h0
      · have h1 : G.Adj b1 v ∧ col b1 v = 1 := ⟨hb1, by simp [col, hb1ne, hbne.symm]⟩
        exact (hlift ⟨x, hxv⟩ ⟨b1, hb1ne⟩).tail h1
  exact isStrong_of_hub v hreach_v hto_v

/-- Case 2: cut-vertex `v` where `V \ {v} = X ⊔ Y`, `X, Y` nonempty, and no arcs go `Y → X`. -/
private lemma case2_cut_vertex {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) (h2 : IsKArcStrong G 2) (v : V) (X Y : Finset V)
    (hvX : v ∉ X) (hvY : v ∉ Y) (hXY_disj : Disjoint X Y)
    (hpart : ∀ w : V, w = v ∨ w ∈ X ∨ w ∈ Y)
    (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (hnoYX : ∀ y ∈ Y, ∀ x ∈ X, ¬ G.Adj y x) : HasSAD G := by
  classical
  have hXY_all : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y := by
    intro x hx y hy
    have hne : x ≠ y := fun h => Finset.disjoint_left.mp hXY_disj hx (h ▸ hy)
    exact (hT.2 x y hne).mpr (hnoYX y hy x hx)
  -- |X| >= 2 and |Y| >= 2
  have hX2 : 2 ≤ X.card := by
    have hinX : 2 ≤ (inCut G X).card := isKArcStrong_two_inCut h2 X hXne (fun h => hvX (h ▸ mem_univ v))
    have hsub : inCut G X ⊆ X.image (fun x => (v, x)) := by
      intro p hp
      rw [mem_inCut] at hp
      rcases hpart p.1 with rfl | h1 | h1
      · exact mem_image.mpr ⟨p.2, hp.2.1, rfl⟩
      · exact (hp.1 h1).elim
      · exact (hnoYX p.1 h1 p.2 hp.2.1 hp.2.2).elim
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  have hY2 : 2 ≤ Y.card := by
    have houtY : 2 ≤ (outCut G Y).card := (isKArcStrong_two_iff G).mp h2 Y hYne (fun h => hvY (h ▸ mem_univ v))
    have hsub : outCut G Y ⊆ Y.image (fun y => (y, v)) := by
      intro p hp
      rw [mem_outCut] at hp
      rcases hpart p.2 with rfl | h2' | h2'
      · exact mem_image.mpr ⟨p.1, hp.1, rfl⟩
      · exact (hnoYX p.1 hp.1 p.2 h2' hp.2.2).elim
      · exact (hp.2.1 h2').elim
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    omega
  let Xv := insert v X
  let Yv := insert v Y
  let vx : ↥Xv := ⟨v, mem_insert_self v X⟩
  let vy : ↥Yv := ⟨v, mem_insert_self v Y⟩
  -- Two disjoint out-branchings of G[X ∪ {v}] rooted at v
  obtain ⟨Bp0, Bp1, hBp_disj⟩ := lovasz_two_forests (indArcs G Xv) {vx} {vx} (singleton_nonempty vx) (by
    intro W hWne
    by_cases hvW : vx ∈ W
    · have hnd : ¬ Disjoint W {vx} := fun hd => Finset.disjoint_left.mp hd hvW (mem_singleton_self vx)
      simp [hnd]
    · have hd : Disjoint W {vx} := Finset.disjoint_singleton_right.mpr hvW
      simp only [hd, ↓reduceIte, add_zero]
      rw [card_arcInCut_indArcs]
      let WV := W.image Subtype.val
      have hWVne : WV.Nonempty := hWne.image _
      have hvWV : v ∉ WV := by
        intro hm; obtain ⟨q, hqW, hqv⟩ := mem_image.mp hm
        exact hvW ((Subtype.ext hqv : q = vx) ▸ hqW)
      have hWV_sub : WV ⊆ X := by
        intro w hw; obtain ⟨q, hqW, rfl⟩ := mem_image.mp hw
        rcases mem_insert.mp q.property with hq | hq
        · exact (hvW ((Subtype.ext hq : q = vx) ▸ hqW)).elim
        · exact hq
      have hcut_eq : inCut G WV ⊆ ((Xv \ WV) ×ˢ WV).filter (fun p => G.Adj p.1 p.2) := by
        intro p hp
        rw [mem_inCut] at hp
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨?_, hp.1⟩, hp.2.1⟩, hp.2.2⟩
        rcases hpart p.1 with hp1v | h1 | h1
        · exact hp1v ▸ mem_insert_self v X
        · exact mem_insert_of_mem h1
        · exact (hnoYX p.1 h1 p.2 (hWV_sub hp.2.1) hp.2.2).elim
      have h2' := isKArcStrong_two_inCut h2 WV hWVne (fun h => hvWV (h ▸ mem_univ v))
      exact h2'.trans (Finset.card_le_card hcut_eq))
  -- Two disjoint in-branchings of G[Y ∪ {v}] rooted at v (as out-branchings of rev G)
  obtain ⟨Bm0, Bm1, hBm_disj⟩ := lovasz_two_forests (indArcs (rev G) Yv) {vy} {vy} (singleton_nonempty vy) (by
    intro W hWne
    by_cases hvW : vy ∈ W
    · have hnd : ¬ Disjoint W {vy} := fun hd => Finset.disjoint_left.mp hd hvW (mem_singleton_self vy)
      simp [hnd]
    · have hd : Disjoint W {vy} := Finset.disjoint_singleton_right.mpr hvW
      simp only [hd, ↓reduceIte, add_zero]
      rw [card_arcInCut_indArcs]
      let WV := W.image Subtype.val
      have hWVne : WV.Nonempty := hWne.image _
      have hvWV : v ∉ WV := by
        intro hm; obtain ⟨q, hqW, hqv⟩ := mem_image.mp hm
        exact hvW ((Subtype.ext hqv : q = vy) ▸ hqW)
      have hWV_sub : WV ⊆ Y := by
        intro w hw; obtain ⟨q, hqW, rfl⟩ := mem_image.mp hw
        rcases mem_insert.mp q.property with hq | hq
        · exact (hvW ((Subtype.ext hq : q = vy) ▸ hqW)).elim
        · exact hq
      have hcut_eq : (outCut G WV).image Prod.swap ⊆
          ((Yv \ WV) ×ˢ WV).filter (fun p => (rev G).Adj p.1 p.2) := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
        rw [mem_outCut] at hq
        refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨?_, hq.2.1⟩, hq.1⟩, hq.2.2⟩
        rcases hpart q.2 with hq2v | h1 | h1
        · change q.2 ∈ insert v Y; rw [hq2v]; exact mem_insert_self v Y
        · exact (hnoYX q.1 (hWV_sub hq.1) q.2 h1 hq.2.2).elim
        · exact mem_insert_of_mem h1
      have h2' := (isKArcStrong_two_iff G).mp h2 WV hWVne (fun h => hvWV (h ▸ mem_univ v))
      rw [← Finset.card_image_of_injective (outCut G WV) Prod.swap_injective] at h2'
      exact h2'.trans (Finset.card_le_card hcut_eq))
  obtain ⟨F0, F1, hF0sub, hF1sub, hFdisj, hFcovX, hFcovY⟩ := bipartite_split_full X Y hX2 hY2
  let C0 := liftArcs Bp0.arcs ∪ liftRevArcs Bm0.arcs ∪ F0
  let C1 := liftArcs Bp1.arcs ∪ liftRevArcs Bm1.arcs ∪ F1
  have hXvYv_disj : ∀ (A : Finset (↥Xv × ↥Xv)) (B : Finset (↥Yv × ↥Yv)),
      A ⊆ indArcs G Xv → B ⊆ indArcs (rev G) Yv → Disjoint (liftArcs A) (liftRevArcs B) := by
    intro A B hA hB
    rw [Finset.disjoint_left]
    intro p hpA hpB
    obtain ⟨hadj, hp1X, hp2X⟩ := liftArcs_adj hA p hpA
    obtain ⟨_, hp1Y, hp2Y⟩ := liftRevArcs_adj hB p hpB
    rcases mem_insert.mp hp1X with h1 | h1 <;> rcases mem_insert.mp hp1Y with h2' | h2'
    · rcases mem_insert.mp hp2X with h3 | h3 <;> rcases mem_insert.mp hp2Y with h4 | h4
      · rw [h1, h3] at hadj; exact hT.1 v hadj
      · exact hvY (h3 ▸ h4)
      · exact hvX (h4 ▸ h3)
      · exact Finset.disjoint_left.mp hXY_disj h3 h4
    · exact hvY (h1 ▸ h2')
    · exact hvX (h2' ▸ h1)
    · exact Finset.disjoint_left.mp hXY_disj h1 h2'
  have hXvF_disj : ∀ (A : Finset (↥Xv × ↥Xv)) (F : Finset (V × V)),
      A ⊆ indArcs G Xv → F ⊆ X ×ˢ Y → Disjoint (liftArcs A) F := by
    intro A F hA hF
    rw [Finset.disjoint_left]
    intro p hpA hpF
    have hp2X := (liftArcs_adj hA p hpA).2.2
    have hp2Y := (mem_product.mp (hF hpF)).2
    rcases mem_insert.mp hp2X with h | h
    · exact hvY (h ▸ hp2Y)
    · exact Finset.disjoint_left.mp hXY_disj h hp2Y
  have hYvF_disj : ∀ (B : Finset (↥Yv × ↥Yv)) (F : Finset (V × V)),
      B ⊆ indArcs (rev G) Yv → F ⊆ X ×ˢ Y → Disjoint (liftRevArcs B) F := by
    intro B F hB hF
    rw [Finset.disjoint_left]
    intro p hpB hpF
    have hp1Y := (liftRevArcs_adj hB p hpB).2.1
    have hp1X := (mem_product.mp (hF hpF)).1
    rcases mem_insert.mp hp1Y with h | h
    · exact hvX (h ▸ hp1X)
    · exact Finset.disjoint_left.mp hXY_disj hp1X h
  refine hasSAD_of_disjoint_sets C0 C1 ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [C0, mem_union] at hp
    rcases hp with (h | h) | h
    · exact (liftArcs_adj Bp0.sub p h).1
    · exact (liftRevArcs_adj Bm0.sub p h).1
    · exact hXY_all p.1 (mem_product.mp (hF0sub h)).1 p.2 (mem_product.mp (hF0sub h)).2
  · intro p hp
    simp only [C1, mem_union] at hp
    rcases hp with (h | h) | h
    · exact (liftArcs_adj Bp1.sub p h).1
    · exact (liftRevArcs_adj Bm1.sub p h).1
    · exact hXY_all p.1 (mem_product.mp (hF1sub h)).1 p.2 (mem_product.mp (hF1sub h)).2
  · simp only [C0, C1, Finset.disjoint_union_left]
    simp only [Finset.disjoint_union_right]
    repeat' constructor
    · exact liftArcs_disjoint hBp_disj
    · exact hXvYv_disj _ _ Bp0.sub Bm1.sub
    · exact hXvF_disj _ _ Bp0.sub hF1sub
    · exact (hXvYv_disj _ _ Bp1.sub Bm0.sub).symm
    · exact liftRevArcs_disjoint hBm_disj
    · exact hYvF_disj _ _ Bm0.sub hF1sub
    · exact (hXvF_disj _ _ Bp1.sub hF0sub).symm
    · exact (hYvF_disj _ _ Bm1.sub hF0sub).symm
    · exact hFdisj
  · -- C0 strong via hub v
    have hBp0_sub : liftArcs Bp0.arcs ⊆ C0 := subset_union_left.trans subset_union_left
    have hBm0_sub : liftRevArcs Bm0.arcs ⊆ C0 := subset_union_right.trans subset_union_left
    have hF0_sub : F0 ⊆ C0 := subset_union_right
    have hv_to_X : ∀ x ∈ X, Relation.ReflTransGen (ofArcs C0).Adj v x := fun x hx => by
      obtain ⟨r, hr, hrv⟩ := Bp0.reach ⟨x, mem_insert_of_mem hx⟩
      have hrv' : r = vx := mem_singleton.mp hr
      subst hrv'
      exact liftArcs_reach hBp0_sub hrv
    have hY_to_v : ∀ y ∈ Y, Relation.ReflTransGen (ofArcs C0).Adj y v := fun y hy => by
      obtain ⟨r, hr, hrv⟩ := Bm0.reach ⟨y, mem_insert_of_mem hy⟩
      have hrv' : r = vy := mem_singleton.mp hr
      subst hrv'
      exact liftRevArcs_reach hBm0_sub hrv
    refine isStrong_of_hub v (fun w => ?_) (fun w => ?_)
    · rcases hpart w with rfl | hw | hw
      · exact .refl
      · exact hv_to_X w hw
      · obtain ⟨x, hx, hxy⟩ := (hFcovY w hw).1
        exact (hv_to_X x hx).tail (hF0_sub hxy)
    · rcases hpart w with rfl | hw | hw
      · exact .refl
      · obtain ⟨y, hy, hxy⟩ := (hFcovX w hw).1
        exact Relation.ReflTransGen.head (hF0_sub hxy) (hY_to_v y hy)
      · exact hY_to_v w hw
  · -- C1 strong via hub v
    have hBp1_sub : liftArcs Bp1.arcs ⊆ C1 := subset_union_left.trans subset_union_left
    have hBm1_sub : liftRevArcs Bm1.arcs ⊆ C1 := subset_union_right.trans subset_union_left
    have hF1_sub : F1 ⊆ C1 := subset_union_right
    have hv_to_X : ∀ x ∈ X, Relation.ReflTransGen (ofArcs C1).Adj v x := fun x hx => by
      obtain ⟨r, hr, hrv⟩ := Bp1.reach ⟨x, mem_insert_of_mem hx⟩
      have hrv' : r = vx := mem_singleton.mp hr
      subst hrv'
      exact liftArcs_reach hBp1_sub hrv
    have hY_to_v : ∀ y ∈ Y, Relation.ReflTransGen (ofArcs C1).Adj y v := fun y hy => by
      obtain ⟨r, hr, hrv⟩ := Bm1.reach ⟨y, mem_insert_of_mem hy⟩
      have hrv' : r = vy := mem_singleton.mp hr
      subst hrv'
      exact liftRevArcs_reach hBm1_sub hrv
    refine isStrong_of_hub v (fun w => ?_) (fun w => ?_)
    · rcases hpart w with rfl | hw | hw
      · exact .refl
      · exact hv_to_X w hw
      · obtain ⟨x, hx, hxy⟩ := (hFcovY w hw).2
        exact (hv_to_X x hx).tail (hF1_sub hxy)
    · rcases hpart w with rfl | hw | hw
      · exact .refl
      · obtain ⟨y, hy, hxy⟩ := (hFcovX w hw).2
        exact Relation.ReflTransGen.head (hF1_sub hxy) (hY_to_v y hy)
      · exact hY_to_v w hw

/-- Case 3: nontrivial 2-arc-cut `(S, Sᶜ)` with `2 ≤ |S| ≤ n - 2` and `(outCut G S).card = 2`. -/
private lemma case3_two_arc_cut {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) (h2 : IsKArcStrong G 2) (S : Finset V)
    (hS2 : 2 ≤ S.card) (hSc2 : 2 ≤ Sᶜ.card) (hcut2 : (outCut G S).card = 2) : HasSAD G := by
  classical
  let Tset := Sᶜ
  have hn2 : 2 ≤ Fintype.card V := by
    have := Finset.card_add_card_compl S
    omega
  -- Prove |S| >= 3 and |Tset| >= 3
  have hS3 : 3 ≤ S.card := by
    by_contra hlt
    have hSe2 : S.card = 2 := by omega
    have hid := tournament_outCut_identity hT S
    rw [hcut2, hSe2] at hid
    have hsum : 4 ≤ ∑ v ∈ S, outDeg G v := by
      calc 4 = ∑ _v ∈ S, 2 := by rw [Finset.sum_const, hSe2]; rfl
        _ ≤ ∑ v ∈ S, outDeg G v := Finset.sum_le_sum fun v _ => two_le_outDeg hT h2 hn2 v
    omega
  have hT3 : 3 ≤ Tset.card := by
    by_contra hlt
    have hTe2 : Tset.card = 2 := by dsimp only [Tset] at hlt ⊢; omega
    have hid := tournament_outCut_identity (isTournament_rev hT) Tset
    have hcut_rev : (outCut (rev G) Tset).card = 2 := by
      rw [card_outCut_rev, inCut_eq_outCut_compl, compl_compl]
      exact hcut2
    rw [hcut_rev, hTe2] at hid
    have hsum : 4 ≤ ∑ v ∈ Tset, outDeg (rev G) v := by
      calc 4 = ∑ _v ∈ Tset, 2 := by rw [Finset.sum_const, hTe2]; rfl
        _ ≤ ∑ v ∈ Tset, outDeg (rev G) v :=
          Finset.sum_le_sum fun v _ => two_le_outDeg (isTournament_rev hT) (isKArcStrong_two_rev h2) hn2 v
    omega
  obtain ⟨e1, e2, hene, hcutEq⟩ := Finset.card_eq_two.mp hcut2
  have he1 : e1 ∈ outCut G S := hcutEq ▸ mem_insert_self e1 {e2}
  have he2 : e2 ∈ outCut G S := hcutEq ▸ mem_insert_of_mem (mem_singleton_self e2)
  rw [mem_outCut] at he1 he2
  let s1 := e1.1; let t1 := e1.2; let s2 := e2.1; let t2 := e2.2
  have hs1 : s1 ∈ S := he1.1
  have ht1 : t1 ∈ Tset := Finset.mem_compl.mpr he1.2.1
  have ha1 : G.Adj s1 t1 := he1.2.2
  have hs2 : s2 ∈ S := he2.1
  have ht2 : t2 ∈ Tset := Finset.mem_compl.mpr he2.2.1
  have ha2 : G.Adj s2 t2 := he2.2.2
  -- Every (t, s) ∈ Tset × S other than (t1, s1) and (t2, s2) is an arc of G!
  have hTS_adj : ∀ t ∈ Tset, ∀ s ∈ S, (t, s) ≠ (t1, s1) → (t, s) ≠ (t2, s2) → G.Adj t s := by
    intro t ht s hs hne1 hne2
    have hts : t ≠ s := fun h => (Finset.mem_compl.mp ht) (h ▸ hs)
    refine (hT.2 t s hts).mpr fun hst => ?_
    have hmem : (s, t) ∈ outCut G S := mem_outCut.mpr ⟨hs, Finset.mem_compl.mp ht, hst⟩
    rw [hcutEq, mem_insert, mem_singleton] at hmem
    rcases hmem with h | h
    · exact hne1 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    · exact hne2 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  -- Disjoint spanning in-branchings Bm0 (at s1) and Bm1 (at s2) of G[S]
  let s1' : ↥S := ⟨s1, hs1⟩
  let s2' : ↥S := ⟨s2, hs2⟩
  obtain ⟨Bm0, Bm1, hBm_disj⟩ := lovasz_two_forests (indArcs (rev G) S) {s1'} {s2'}
      (singleton_nonempty s1') (by
    intro W hWne
    rw [card_arcInCut_indArcs]
    let WV := W.image Subtype.val
    have hWVne : WV.Nonempty := hWne.image _
    have hWVsub : WV ⊆ S := fun w hw => by obtain ⟨q, _, rfl⟩ := mem_image.mp hw; exact q.property
    have hWVnu : WV ≠ univ := fun h => (Finset.mem_compl.mp ht1) (hWVsub (h ▸ mem_univ t1))
    have h2' := (isKArcStrong_two_iff G).mp h2 WV hWVne hWVnu
    -- Split outCut G WV into arcs staying in S and arcs going to Tset (subset of {e1, e2})
    have hsub : outCut G WV ⊆
        (((S \ WV) ×ˢ WV).filter (fun p => (rev G).Adj p.1 p.2)).image Prod.swap ∪
        ((if Disjoint W {s1'} then ∅ else {e1}) ∪ (if Disjoint W {s2'} then ∅ else {e2})) := by
      intro p hp
      rw [mem_outCut] at hp
      by_cases hp2S : p.2 ∈ S
      · refine mem_union_left _ (mem_image.mpr ⟨p.swap, ?_, Prod.swap_swap p⟩)
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hp2S, hp.2.1⟩, hp.1⟩, hp.2.2⟩
      · have hpCut : p ∈ outCut G S := mem_outCut.mpr ⟨hWVsub hp.1, hp2S, hp.2.2⟩
        rw [hcutEq, mem_insert, mem_singleton] at hpCut
        refine mem_union_right _ ?_
        rcases hpCut with rfl | rfl
        · refine mem_union_left _ ?_
          have hnd : ¬ Disjoint W {s1'} := by
            intro hd
            obtain ⟨q, hqW, hqv⟩ := mem_image.mp hp.1
            exact Finset.disjoint_left.mp hd hqW (mem_singleton.mpr (Subtype.ext hqv))
          simp [hnd]
        · refine mem_union_right _ ?_
          have hnd : ¬ Disjoint W {s2'} := by
            intro hd
            obtain ⟨q, hqW, hqv⟩ := mem_image.mp hp.1
            exact Finset.disjoint_left.mp hd hqW (mem_singleton.mpr (Subtype.ext hqv))
          simp [hnd]
    have hcard := (h2'.trans (Finset.card_le_card hsub)).trans (Finset.card_union_le _ _)
    rw [Finset.card_image_of_injective _ Prod.swap_injective] at hcard
    have hcard2 := Finset.card_union_le
      (if Disjoint W {s1'} then (∅ : Finset (V × V)) else {e1})
      (if Disjoint W {s2'} then (∅ : Finset (V × V)) else {e2})
    by_cases hd1 : Disjoint W {s1'} <;> by_cases hd2 : Disjoint W {s2'} <;>
      simp only [hd1, hd2, ↓reduceIte, card_singleton, card_empty, empty_union, union_empty] at hcard hcard2 ⊢ <;> omega)
  -- Disjoint spanning out-branchings Bp0 (at t1) and Bp1 (at t2) of G[Tset]
  let t1' : ↥Tset := ⟨t1, ht1⟩
  let t2' : ↥Tset := ⟨t2, ht2⟩
  obtain ⟨Bp0, Bp1, hBp_disj⟩ := lovasz_two_forests (indArcs G Tset) {t1'} {t2'}
      (singleton_nonempty t1') (by
    intro W hWne
    rw [card_arcInCut_indArcs]
    let WV := W.image Subtype.val
    have hWVne : WV.Nonempty := hWne.image _
    have hWVsub : WV ⊆ Tset := fun w hw => by obtain ⟨q, _, rfl⟩ := mem_image.mp hw; exact q.property
    have hWVnu : WV ≠ univ := fun h => (Finset.mem_compl.mp (hWVsub (h ▸ mem_univ s1))) hs1
    have h2' := isKArcStrong_two_inCut h2 WV hWVne hWVnu
    have hsub : inCut G WV ⊆
        ((Tset \ WV) ×ˢ WV).filter (fun p => G.Adj p.1 p.2) ∪
        ((if Disjoint W {t1'} then ∅ else {e1}) ∪ (if Disjoint W {t2'} then ∅ else {e2})) := by
      intro p hp
      rw [mem_inCut] at hp
      by_cases hp1T : p.1 ∈ Tset
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hp1T, hp.1⟩, hp.2.1⟩, hp.2.2⟩)
      · have hp1S : p.1 ∈ S := by simpa [Tset] using hp1T
        have hpCut : p ∈ outCut G S := mem_outCut.mpr ⟨hp1S, Finset.mem_compl.mp (hWVsub hp.2.1), hp.2.2⟩
        rw [hcutEq, mem_insert, mem_singleton] at hpCut
        refine mem_union_right _ ?_
        rcases hpCut with rfl | rfl
        · refine mem_union_left _ ?_
          have hnd : ¬ Disjoint W {t1'} := by
            intro hd
            obtain ⟨q, hqW, hqv⟩ := mem_image.mp hp.2.1
            exact Finset.disjoint_left.mp hd hqW (mem_singleton.mpr (Subtype.ext hqv))
          simp [hnd]
        · refine mem_union_right _ ?_
          have hnd : ¬ Disjoint W {t2'} := by
            intro hd
            obtain ⟨q, hqW, hqv⟩ := mem_image.mp hp.2.1
            exact Finset.disjoint_left.mp hd hqW (mem_singleton.mpr (Subtype.ext hqv))
          simp [hnd]
    have hcard := (h2'.trans (Finset.card_le_card hsub)).trans (Finset.card_union_le _ _)
    have hcard2 := Finset.card_union_le
      (if Disjoint W {t1'} then (∅ : Finset (V × V)) else {e1})
      (if Disjoint W {t2'} then (∅ : Finset (V × V)) else {e2})
    by_cases hd1 : Disjoint W {t1'} <;> by_cases hd2 : Disjoint W {t2'} <;>
      simp only [hd1, hd2, ↓reduceIte, card_singleton, card_empty, empty_union, union_empty] at hcard hcard2 ⊢ <;> omega)
  -- Build F0, F1 on T' × S' avoiding (t1, s1) and (t2, s2)
  let T' : Finset V := if t1 = t2 then Tset.erase t1 else Tset
  let S' : Finset V := if s1 = s2 then S.erase s1 else S
  have hT'sub : T' ⊆ Tset := by dsimp [T']; split_ifs; exact erase_subset _ _; exact Subset.rfl
  have hS'sub : S' ⊆ S := by dsimp [S']; split_ifs; exact erase_subset _ _; exact Subset.rfl
  have hF_exists : ∃ F0 F1 : Finset (V × V),
      F0 ⊆ T' ×ˢ S' ∧ F1 ⊆ T' ×ˢ S' ∧ Disjoint F0 F1 ∧
      (∀ p ∈ F0, G.Adj p.1 p.2) ∧ (∀ p ∈ F1, G.Adj p.1 p.2) ∧
      (∀ t ∈ T', (∃ s ∈ S', (t, s) ∈ F0) ∧ (∃ s ∈ S', (t, s) ∈ F1)) ∧
      (∀ s ∈ S', (∃ t ∈ T', (t, s) ∈ F0) ∧ (∃ t ∈ T', (t, s) ∈ F1)) := by
    by_cases hteq : t1 = t2
    · have hT'2 : 2 ≤ T'.card := by
        simp only [T', if_pos hteq, card_erase_of_mem ht1]; omega
      have hS'2 : 2 ≤ S'.card := by
        dsimp [S']; split_ifs
        · rw [card_erase_of_mem hs1]; omega
        · omega
      obtain ⟨F0, F1, h0, h1, hd, hcT, hcS⟩ := bipartite_split_full T' S' hT'2 hS'2
      refine ⟨F0, F1, h0, h1, hd, ?_, ?_, hcT, hcS⟩
      · intro p hp
        have hm := mem_product.mp (h0 hp)
        have hnt1 : p.1 ≠ t1 := by
          have := hm.1; simp only [T', if_pos hteq, mem_erase] at this; exact this.1
        exact hTS_adj p.1 (hT'sub hm.1) p.2 (hS'sub hm.2)
          (fun h => hnt1 (Prod.mk.inj h).1) (fun h => hnt1 ((Prod.mk.inj h).1.trans hteq.symm))
      · intro p hp
        have hm := mem_product.mp (h1 hp)
        have hnt1 : p.1 ≠ t1 := by
          have := hm.1; simp only [T', if_pos hteq, mem_erase] at this; exact this.1
        exact hTS_adj p.1 (hT'sub hm.1) p.2 (hS'sub hm.2)
          (fun h => hnt1 (Prod.mk.inj h).1) (fun h => hnt1 ((Prod.mk.inj h).1.trans hteq.symm))
    · by_cases hseq : s1 = s2
      · have hT'2 : 2 ≤ T'.card := by simp only [T', if_neg hteq]; omega
        have hS'2 : 2 ≤ S'.card := by
          simp only [S', if_pos hseq, card_erase_of_mem hs1]; omega
        obtain ⟨F0, F1, h0, h1, hd, hcT, hcS⟩ := bipartite_split_full T' S' hT'2 hS'2
        refine ⟨F0, F1, h0, h1, hd, ?_, ?_, hcT, hcS⟩
        · intro p hp
          have hm := mem_product.mp (h0 hp)
          have hns1 : p.2 ≠ s1 := by
            have := hm.2; simp only [S', if_pos hseq, mem_erase] at this; exact this.1
          exact hTS_adj p.1 (hT'sub hm.1) p.2 (hS'sub hm.2)
            (fun h => hns1 (Prod.mk.inj h).2) (fun h => hns1 ((Prod.mk.inj h).2.trans hseq.symm))
        · intro p hp
          have hm := mem_product.mp (h1 hp)
          have hns1 : p.2 ≠ s1 := by
            have := hm.2; simp only [S', if_pos hseq, mem_erase] at this; exact this.1
          exact hTS_adj p.1 (hT'sub hm.1) p.2 (hS'sub hm.2)
            (fun h => hns1 (Prod.mk.inj h).2) (fun h => hns1 ((Prod.mk.inj h).2.trans hseq.symm))
      · have hT'eq : T' = Tset := if_neg hteq
        have hS'eq : S' = S := if_neg hseq
        rw [hT'eq, hS'eq]
        obtain ⟨F0, F1, h0, h1, hd, ha0, ha1', hcT, hcS⟩ :=
          bipartite_split_minus_two Tset S t1 t2 s1 s2 ht1 ht2 hteq hs1 hs2 hseq hT3 hS3
        refine ⟨F0, F1, h0, h1, hd, ?_, ?_, hcT, hcS⟩
        · intro p hp
          have hm := mem_product.mp (h0 hp)
          exact hTS_adj p.1 hm.1 p.2 hm.2 (ha0 p hp).1 (ha0 p hp).2
        · intro p hp
          have hm := mem_product.mp (h1 hp)
          exact hTS_adj p.1 hm.1 p.2 hm.2 (ha1' p hp).1 (ha1' p hp).2
  obtain ⟨F0, F1, hF0sub, hF1sub, hFdisj, hF0adj, hF1adj, hFcovT, hFcovS⟩ := hF_exists
  let C0 := liftRevArcs Bm0.arcs ∪ {e1} ∪ liftArcs Bp0.arcs ∪ F0
  let C1 := liftRevArcs Bm1.arcs ∪ {e2} ∪ liftArcs Bp1.arcs ∪ F1
  have hST_disj : Disjoint S Tset := disjoint_compl_right
  -- Helper showing reachability in a color class
  have hstrong_class : ∀ (Bm : OutForest (indArcs (rev G) S) {s1'})
      (Bp : OutForest (indArcs G Tset) {t1'})
      (F : Finset (V × V)),
      F ⊆ T' ×ˢ S' →
      (∀ t ∈ T', ∃ s ∈ S', (t, s) ∈ F) →
      (∀ s ∈ S', ∃ t ∈ T', (t, s) ∈ F) →
      IsStrong (ofArcs (liftRevArcs Bm.arcs ∪ {(s1, t1)} ∪ liftArcs Bp.arcs ∪ F)) := by
    intro Bm Bp F hFsub hcT hcS
    let C := liftRevArcs Bm.arcs ∪ {(s1, t1)} ∪ liftArcs Bp.arcs ∪ F
    have hBm_sub : liftRevArcs Bm.arcs ⊆ C :=
      (subset_union_left.trans subset_union_left).trans subset_union_left
    have he_mem : (s1, t1) ∈ C :=
      ((subset_union_right.trans subset_union_left).trans subset_union_left) (mem_singleton_self _)
    have hBp_sub : liftArcs Bp.arcs ⊆ C := subset_union_right.trans subset_union_left
    have hF_sub : F ⊆ C := subset_union_right
    have hS_to_s1 : ∀ s ∈ S, Relation.ReflTransGen (ofArcs C).Adj s s1 := fun s hs => by
      obtain ⟨r, hr, hrv⟩ := Bm.reach ⟨s, hs⟩
      have hre : r = s1' := mem_singleton.mp hr
      subst hre
      exact liftRevArcs_reach hBm_sub hrv
    have ht1_to_T : ∀ t ∈ Tset, Relation.ReflTransGen (ofArcs C).Adj t1 t := fun t ht => by
      obtain ⟨r, hr, hrv⟩ := Bp.reach ⟨t, ht⟩
      have hre : r = t1' := mem_singleton.mp hr
      subst hre
      exact liftArcs_reach hBp_sub hrv
    have ht1_to_S' : ∀ s ∈ S', Relation.ReflTransGen (ofArcs C).Adj t1 s := fun s hs => by
      obtain ⟨t, ht, hts⟩ := hcS s hs
      exact (ht1_to_T t (hT'sub ht)).tail (hF_sub hts)
    have hT'_to_s1 : ∀ t ∈ T', Relation.ReflTransGen (ofArcs C).Adj t s1 := fun t ht => by
      obtain ⟨s, hs, hts⟩ := hcT t ht
      exact Relation.ReflTransGen.head (hF_sub hts) (hS_to_s1 s (hS'sub hs))
    refine isStrong_of_hub t1 (fun w => ?_) (fun w => ?_)
    · by_cases hw : w ∈ S
      · by_cases hw' : w ∈ S'
        · exact ht1_to_S' w hw'
        · -- w ∉ S' forces w = s1! Pick any s' ∈ S' and go t1 ↝ s' ↝ s1 = w!
          have hw1 : w = s1 := by
            dsimp [S'] at hw'
            split_ifs at hw'
            · by_contra hne; exact hw' (mem_erase.mpr ⟨hne, hw⟩)
            · exact (hw' hw).elim
          subst hw1
          have hS'ne : S'.Nonempty := by
            rw [← Finset.card_pos]; dsimp [S']; split_ifs
            · rw [card_erase_of_mem hs1]; omega
            · omega
          obtain ⟨s0, hs0⟩ := hS'ne
          exact (ht1_to_S' s0 hs0).trans (hS_to_s1 s0 (hS'sub hs0))
      · exact ht1_to_T w (Finset.mem_compl.mpr hw)
    · by_cases hw : w ∈ S
      · exact (hS_to_s1 w hw).tail he_mem
      · have hwT : w ∈ Tset := Finset.mem_compl.mpr hw
        by_cases hw' : w ∈ T'
        · exact (hT'_to_s1 w hw').tail he_mem
        · -- w ∉ T' forces w = t1!
          have hw1 : w = t1 := by
            dsimp [T'] at hw'
            split_ifs at hw'
            · by_contra hne; exact hw' (mem_erase.mpr ⟨hne, hwT⟩)
            · exact (hw' hwT).elim
          subst hw1
          exact .refl
  have hstrong_class2 : ∀ (Bm : OutForest (indArcs (rev G) S) {s2'})
      (Bp : OutForest (indArcs G Tset) {t2'})
      (F : Finset (V × V)),
      F ⊆ T' ×ˢ S' →
      (∀ t ∈ T', ∃ s ∈ S', (t, s) ∈ F) →
      (∀ s ∈ S', ∃ t ∈ T', (t, s) ∈ F) →
      IsStrong (ofArcs (liftRevArcs Bm.arcs ∪ {(s2, t2)} ∪ liftArcs Bp.arcs ∪ F)) := by
    intro Bm Bp F hFsub hcT hcS
    let C := liftRevArcs Bm.arcs ∪ {(s2, t2)} ∪ liftArcs Bp.arcs ∪ F
    have hBm_sub : liftRevArcs Bm.arcs ⊆ C :=
      (subset_union_left.trans subset_union_left).trans subset_union_left
    have he_mem : (s2, t2) ∈ C :=
      ((subset_union_right.trans subset_union_left).trans subset_union_left) (mem_singleton_self _)
    have hBp_sub : liftArcs Bp.arcs ⊆ C := subset_union_right.trans subset_union_left
    have hF_sub : F ⊆ C := subset_union_right
    have hS_to_s2 : ∀ s ∈ S, Relation.ReflTransGen (ofArcs C).Adj s s2 := fun s hs => by
      obtain ⟨r, hr, hrv⟩ := Bm.reach ⟨s, hs⟩
      have hre : r = s2' := mem_singleton.mp hr
      subst hre
      exact liftRevArcs_reach hBm_sub hrv
    have ht2_to_T : ∀ t ∈ Tset, Relation.ReflTransGen (ofArcs C).Adj t2 t := fun t ht => by
      obtain ⟨r, hr, hrv⟩ := Bp.reach ⟨t, ht⟩
      have hre : r = t2' := mem_singleton.mp hr
      subst hre
      exact liftArcs_reach hBp_sub hrv
    have ht2_to_S' : ∀ s ∈ S', Relation.ReflTransGen (ofArcs C).Adj t2 s := fun s hs => by
      obtain ⟨t, ht, hts⟩ := hcS s hs
      exact (ht2_to_T t (hT'sub ht)).tail (hF_sub hts)
    have hT'_to_s2 : ∀ t ∈ T', Relation.ReflTransGen (ofArcs C).Adj t s2 := fun t ht => by
      obtain ⟨s, hs, hts⟩ := hcT t ht
      exact Relation.ReflTransGen.head (hF_sub hts) (hS_to_s2 s (hS'sub hs))
    refine isStrong_of_hub t2 (fun w => ?_) (fun w => ?_)
    · by_cases hw : w ∈ S
      · by_cases hw' : w ∈ S'
        · exact ht2_to_S' w hw'
        · have hw2 : w = s2 := by
            dsimp [S'] at hw'
            split_ifs at hw' with hseq
            · by_contra hne; exact hw' (mem_erase.mpr ⟨hseq ▸ hne, hw⟩)
            · exact (hw' hw).elim
          subst hw2
          have hS'ne : S'.Nonempty := by
            rw [← Finset.card_pos]; dsimp [S']; split_ifs
            · rw [card_erase_of_mem hs1]; omega
            · omega
          obtain ⟨s0, hs0⟩ := hS'ne
          exact (ht2_to_S' s0 hs0).trans (hS_to_s2 s0 (hS'sub hs0))
      · exact ht2_to_T w (Finset.mem_compl.mpr hw)
    · by_cases hw : w ∈ S
      · exact (hS_to_s2 w hw).tail he_mem
      · have hwT : w ∈ Tset := Finset.mem_compl.mpr hw
        by_cases hw' : w ∈ T'
        · exact (hT'_to_s2 w hw').tail he_mem
        · have hw2 : w = t2 := by
            dsimp [T'] at hw'
            split_ifs at hw' with hteq
            · by_contra hne; exact hw' (mem_erase.mpr ⟨hteq ▸ hne, hwT⟩)
            · exact (hw' hwT).elim
          subst hw2
          exact .refl
  refine hasSAD_of_disjoint_sets C0 C1 ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [C0, mem_union, mem_singleton] at hp
    rcases hp with ((h | rfl) | h) | h
    · exact (liftRevArcs_adj Bm0.sub p h).1
    · exact ha1
    · exact (liftArcs_adj Bp0.sub p h).1
    · exact hF0adj p h
  · intro p hp
    simp only [C1, mem_union, mem_singleton] at hp
    rcases hp with ((h | rfl) | h) | h
    · exact (liftRevArcs_adj Bm1.sub p h).1
    · exact ha2
    · exact (liftArcs_adj Bp1.sub p h).1
    · exact hF1adj p h
  · -- Pairwise disjointness across the 4 disjoint quadrants S×S, S×Tset, Tset×Tset, Tset×S!
    have hdisj_quad : ∀ {A B : Finset (V × V)} (P Q : V × V → Prop),
        (∀ p ∈ A, P p) → (∀ p ∈ B, Q p) → (∀ p, P p → Q p → False) → Disjoint A B := by
      intro A B P Q hA hB hPQ
      rw [Finset.disjoint_left]
      intro p hpA hpB
      exact hPQ p (hA p hpA) (hB p hpB)
    have h0S : ∀ p ∈ liftRevArcs Bm0.arcs, p.1 ∈ S ∧ p.2 ∈ S := fun p hp => (liftRevArcs_adj Bm0.sub p hp).2
    have h1S : ∀ p ∈ liftRevArcs Bm1.arcs, p.1 ∈ S ∧ p.2 ∈ S := fun p hp => (liftRevArcs_adj Bm1.sub p hp).2
    have h0T : ∀ p ∈ liftArcs Bp0.arcs, p.1 ∈ Tset ∧ p.2 ∈ Tset := fun p hp => (liftArcs_adj Bp0.sub p hp).2
    have h1T : ∀ p ∈ liftArcs Bp1.arcs, p.1 ∈ Tset ∧ p.2 ∈ Tset := fun p hp => (liftArcs_adj Bp1.sub p hp).2
    have h0ST : ∀ p ∈ ({e1} : Finset (V × V)), p.1 ∈ S ∧ p.2 ∈ Tset := by
      intro p hp; rw [mem_singleton.mp hp]; exact ⟨hs1, ht1⟩
    have h1ST : ∀ p ∈ ({e2} : Finset (V × V)), p.1 ∈ S ∧ p.2 ∈ Tset := by
      intro p hp; rw [mem_singleton.mp hp]; exact ⟨hs2, ht2⟩
    have h0TS : ∀ p ∈ F0, p.1 ∈ Tset ∧ p.2 ∈ S := fun p hp =>
      ⟨hT'sub (mem_product.mp (hF0sub hp)).1, hS'sub (mem_product.mp (hF0sub hp)).2⟩
    have h1TS : ∀ p ∈ F1, p.1 ∈ Tset ∧ p.2 ∈ S := fun p hp =>
      ⟨hT'sub (mem_product.mp (hF1sub hp)).1, hS'sub (mem_product.mp (hF1sub hp)).2⟩
    simp only [C0, C1, Finset.disjoint_union_left]
    simp only [Finset.disjoint_union_right]
    repeat' constructor
    · exact liftRevArcs_disjoint hBm_disj
    · exact hdisj_quad _ _ h0S h1ST fun p a b => Finset.disjoint_left.mp hST_disj a.2 b.2
    · exact hdisj_quad _ _ h0S h1T fun p a b => Finset.disjoint_left.mp hST_disj a.1 b.1
    · exact hdisj_quad _ _ h0S h1TS fun p a b => Finset.disjoint_left.mp hST_disj a.1 b.1
    · exact hdisj_quad _ _ h0ST h1S fun p a b => Finset.disjoint_left.mp hST_disj b.2 a.2
    · exact Finset.disjoint_singleton.mpr hene
    · exact hdisj_quad _ _ h0ST h1T fun p a b => Finset.disjoint_left.mp hST_disj a.1 b.1
    · exact hdisj_quad _ _ h0ST h1TS fun p a b => Finset.disjoint_left.mp hST_disj a.1 b.1
    · exact hdisj_quad _ _ h0T h1S fun p a b => Finset.disjoint_left.mp hST_disj b.1 a.1
    · exact hdisj_quad _ _ h0T h1ST fun p a b => Finset.disjoint_left.mp hST_disj b.1 a.1
    · exact liftArcs_disjoint hBp_disj
    · exact hdisj_quad _ _ h0T h1TS fun p a b => Finset.disjoint_left.mp hST_disj b.2 a.2
    · exact hdisj_quad _ _ h0TS h1S fun p a b => Finset.disjoint_left.mp hST_disj b.1 a.1
    · exact hdisj_quad _ _ h0TS h1ST fun p a b => Finset.disjoint_left.mp hST_disj b.1 a.1
    · exact hdisj_quad _ _ h0TS h1T fun p a b => Finset.disjoint_left.mp hST_disj a.2 b.2
    · exact hFdisj
  · exact hstrong_class Bm0 Bp0 F0 hF0sub (fun t ht => (hFcovT t ht).1) (fun s hs => (hFcovS s hs).1)
  · exact hstrong_class2 Bm1 Bp1 F1 hF1sub (fun t ht => (hFcovT t ht).2) (fun s hs => (hFcovS s hs).2)

/-! ### Section 6: Case 4 (`|A| ∈ {2, 3}` and by reversal `|B| ∈ {2, 3}`) -/

/-- No nontrivial 2-arc-cut predicate: every `S` with `2 ≤ |S| ≤ n - 2` has `3 ≤ |outCut G S|`. -/
private def NoNontrivTwoCut {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) : Prop :=
  ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card → 3 ≤ (outCut G S).card

private lemma noNontrivTwoCut_inCut {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hno : NoNontrivTwoCut G) (S : Finset V) (h1 : 2 ≤ S.card) (h2 : 2 ≤ Sᶜ.card) :
    3 ≤ (inCut G S).card := by
  rw [inCut_eq_outCut_compl]
  exact hno Sᶜ h2 (by simpa using h1)

private lemma lovasz_arith_three (e g : ℕ) (p0 p1 p2 : Prop)
    [Decidable p0] [Decidable p1] [Decidable p2] [Decidable (¬ p0)] [Decidable (¬ p1 ∧ ¬ p2)]
    (hcut : g ≤ e + (if p0 then 1 else 0) + (if p1 then 1 else 0) + (if p2 then 1 else 0))
    (hcase : 3 ≤ g ∨ (2 ≤ g ∧ ¬ (p1 ∧ p2))) :
    2 ≤ e + (if ¬ p0 then 0 else 1) + (if ¬ p1 ∧ ¬ p2 then 0 else 1) := by
  have ha : (if p0 then 1 else 0) = (if ¬ p0 then 0 else 1) := by
    by_cases h : p0
    · rw [if_pos h, if_neg (not_not.mpr h)]
    · rw [if_neg h, if_pos h]
  have hb1 : (if p1 then 1 else 0) + (if p2 then 1 else 0) ≤ (if ¬ p1 ∧ ¬ p2 then 0 else 1) + 1 := by
    by_cases h1 : p1 <;> by_cases h2 : p2
    · rw [if_pos h1, if_pos h2, if_neg (fun h => h.1 h1)]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h.1 h1)]; omega
    · rw [if_neg h1, if_pos h2, if_neg (fun h => h.2 h2)]; omega
    · rw [if_neg h1, if_neg h2, if_pos ⟨h1, h2⟩]; omega
  rcases hcase with h3 | ⟨h2g, hnb⟩
  · omega
  · have hb2 : (if p1 then 1 else 0) + (if p2 then 1 else 0) = (if ¬ p1 ∧ ¬ p2 then 0 else 1) := by
      by_cases h1 : p1 <;> by_cases h2 : p2
      · exact (hnb ⟨h1, h2⟩).elim
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h.1 h1)]
      · rw [if_neg h1, if_pos h2, if_neg (fun h => h.2 h2)]
      · rw [if_neg h1, if_neg h2, if_pos ⟨h1, h2⟩]
    omega

private lemma lovasz_arith_eq (e g : ℕ) (p0 : Prop)
    [Decidable p0] [Decidable (¬ p0)] [Decidable (¬ p0 ∧ ¬ p0)]
    (hcut : g ≤ e + (if p0 then 1 else 0) + (if p0 then 1 else 0) + (if p0 then 1 else 0))
    (h2 : 2 ≤ g) :
    2 ≤ e + (if ¬ p0 then 0 else 1) + (if ¬ p0 ∧ ¬ p0 then 0 else 1) := by
  by_cases h0 : p0
  · rw [if_neg (not_not.mpr h0), if_neg (fun h => h.1 h0)]; omega
  · rw [if_neg h0] at hcut
    rw [if_pos h0, if_pos ⟨h0, h0⟩]; omega

/-- Case 4a: a 3-cycle `a0 → a1 → a2 → a0` of vertices with `outDeg = 2`, out-arcs `a_i → x_i`
into `Y = {a0, a1, a2}ᶜ` (`|Y| ≥ 3`), and `x1 ≠ x2 ∨ (x0 = x1 ∧ x1 = x2)`. -/
private lemma case4_cycle3_oriented {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) (h2 : IsKArcStrong G 2) (hno : NoNontrivTwoCut G)
    (a0 a1 a2 x0 x1 x2 : V)
    (ha01 : G.Adj a0 a1) (ha12 : G.Adj a1 a2) (ha20 : G.Adj a2 a0)
    (hx0 : G.Adj a0 x0) (hx1 : G.Adj a1 x1) (hx2 : G.Adj a2 x2)
    (hx0Y : x0 ∉ ({a0, a1, a2} : Finset V))
    (hx1Y : x1 ∉ ({a0, a1, a2} : Finset V))
    (hx2Y : x2 ∉ ({a0, a1, a2} : Finset V))
    (hd0 : outDeg G a0 = 2) (hd1 : outDeg G a1 = 2) (hd2 : outDeg G a2 = 2)
    (hY3 : 3 ≤ ({a0, a1, a2}ᶜ : Finset V).card)
    (hxord : x1 ≠ x2 ∨ (x0 = x1 ∧ x1 = x2)) : HasSAD G := by
  classical
  let A : Finset V := {a0, a1, a2}
  let Y : Finset V := Aᶜ
  have hYcard : 3 ≤ Y.card := hY3
  have hne01 : a0 ≠ a1 := fun h => hT.1 a0 (h ▸ ha01)
  have hne12 : a1 ≠ a2 := fun h => hT.1 a1 (h ▸ ha12)
  have hne20 : a2 ≠ a0 := fun h => hT.1 a2 (h ▸ ha20)
  have hAcard : A.card = 3 := by simp [A, hne01, hne12, hne20.symm]
  have hx0m : x0 ∈ Y := Finset.mem_compl.mpr hx0Y
  have hx1m : x1 ∈ Y := Finset.mem_compl.mpr hx1Y
  have hx2m : x2 ∈ Y := Finset.mem_compl.mpr hx2Y
  -- Exact out-neighbor sets of a0, a1, a2
  have hout_a0 : ∀ w : V, G.Adj a0 w → w = a1 ∨ w = x0 := by
    have hx0a1 : x0 ≠ a1 := fun h => hx0Y (by simp [h])
    have hsub : ({a1, x0} : Finset V) ⊆ univ.filter (fun w => G.Adj a0 w) := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
    have hcard : ({a1, x0} : Finset V).card = (univ.filter (fun w => G.Adj a0 w)).card := by
      rw [Finset.card_pair hx0a1.symm]; exact hd0.symm
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro w hw
    have : w ∈ ({a1, x0} : Finset V) := heq ▸ mem_filter.mpr ⟨mem_univ _, hw⟩
    simpa using this
  have hout_a1 : ∀ w : V, G.Adj a1 w → w = a2 ∨ w = x1 := by
    have hx1a2 : x1 ≠ a2 := fun h => hx1Y (by simp [h])
    have hsub : ({a2, x1} : Finset V) ⊆ univ.filter (fun w => G.Adj a1 w) := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
    have hcard : ({a2, x1} : Finset V).card = (univ.filter (fun w => G.Adj a1 w)).card := by
      rw [Finset.card_pair hx1a2.symm]; exact hd1.symm
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro w hw
    have : w ∈ ({a2, x1} : Finset V) := heq ▸ mem_filter.mpr ⟨mem_univ _, hw⟩
    simpa using this
  have hout_a2 : ∀ w : V, G.Adj a2 w → w = a0 ∨ w = x2 := by
    have hx2a0 : x2 ≠ a0 := fun h => hx2Y (by simp [h])
    have hsub : ({a0, x2} : Finset V) ⊆ univ.filter (fun w => G.Adj a2 w) := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
    have hcard : ({a0, x2} : Finset V).card = (univ.filter (fun w => G.Adj a2 w)).card := by
      rw [Finset.card_pair hx2a0.symm]; exact hd2.symm
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro w hw
    have : w ∈ ({a0, x2} : Finset V) := heq ▸ mem_filter.mpr ⟨mem_univ _, hw⟩
    simpa using this
  -- Return arcs from Y to A
  have hy_a0 : ∀ y ∈ Y, y ≠ x0 → G.Adj y a0 := fun y hy hne => by
    have hya : y ≠ a0 := fun h => (Finset.mem_compl.mp hy) (by simp [A, h])
    refine (hT.2 y a0 hya).mpr fun ha => ?_
    rcases hout_a0 y ha with rfl | rfl
    · exact (Finset.mem_compl.mp hy) (by simp [A])
    · exact hne rfl
  have hy_a1 : ∀ y ∈ Y, y ≠ x1 → G.Adj y a1 := fun y hy hne => by
    have hya : y ≠ a1 := fun h => (Finset.mem_compl.mp hy) (by simp [A, h])
    refine (hT.2 y a1 hya).mpr fun ha => ?_
    rcases hout_a1 y ha with rfl | rfl
    · exact (Finset.mem_compl.mp hy) (by simp [A])
    · exact hne rfl
  have hy_a2 : ∀ y ∈ Y, y ≠ x2 → G.Adj y a2 := fun y hy hne => by
    have hya : y ≠ a2 := fun h => (Finset.mem_compl.mp hy) (by simp [A, h])
    refine (hT.2 y a2 hya).mpr fun ha => ?_
    rcases hout_a2 y ha with rfl | rfl
    · exact (Finset.mem_compl.mp hy) (by simp [A])
    · exact hne rfl
  -- Generalized Lovasz on G[Y] with R1 = {x0}, R2 = {x1, x2}
  let x0' : ↥Y := ⟨x0, hx0m⟩
  let x1' : ↥Y := ⟨x1, hx1m⟩
  let x2' : ↥Y := ⟨x2, hx2m⟩
  obtain ⟨B0, B1, hB_disj⟩ := lovasz_two_forests (indArcs G Y) {x0'} {x1', x2'}
      (singleton_nonempty x0') (by
    intro W hWne
    rw [card_arcInCut_indArcs]
    let WV := W.image Subtype.val
    have hWVne : WV.Nonempty := hWne.image _
    have hWVsub : WV ⊆ Y := fun w hw => by obtain ⟨q, _, rfl⟩ := mem_image.mp hw; exact q.property
    have hWV_card : WV.card = W.card := Finset.card_image_of_injective W Subtype.val_injective
    have hWVc : A ⊆ WVᶜ := fun a ha => Finset.mem_compl.mpr fun hw => (Finset.mem_compl.mp (hWVsub hw)) ha
    have hWVc3 : 3 ≤ WVᶜ.card := hAcard ▸ Finset.card_le_card hWVc
    have hWVnu : WV ≠ univ := fun h => by
      have : WVᶜ = ∅ := by rw [h, compl_univ]
      rw [this] at hWVc3; simp at hWVc3
    have hsub : inCut G WV ⊆
        ((Y \ WV) ×ˢ WV).filter (fun p => G.Adj p.1 p.2) ∪
        ((if x0 ∈ WV then {(a0, x0)} else ∅) ∪
          ((if x1 ∈ WV then {(a1, x1)} else ∅) ∪ (if x2 ∈ WV then {(a2, x2)} else ∅))) := by
      intro p hp
      rw [mem_inCut] at hp
      by_cases hp1Y : p.1 ∈ Y
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hp1Y, hp.1⟩, hp.2.1⟩, hp.2.2⟩)
      · have hp1A : p.1 ∈ A := by simpa [Y] using hp1Y
        refine mem_union_right _ ?_
        simp only [A, mem_insert, mem_singleton] at hp1A
        rcases hp1A with h1 | h1 | h1
        · rcases hout_a0 p.2 (h1 ▸ hp.2.2) with h2' | h2'
          · exact ((Finset.mem_compl.mp (hWVsub hp.2.1)) (by simp [A, h2'])).elim
          · refine mem_union_left _ ?_
            have hx0W : x0 ∈ WV := h2' ▸ hp.2.1
            have hpEq : p = (a0, x0) := Prod.ext h1 h2'
            simp [hx0W, hpEq]
        · rcases hout_a1 p.2 (h1 ▸ hp.2.2) with h2' | h2'
          · exact ((Finset.mem_compl.mp (hWVsub hp.2.1)) (by simp [A, h2'])).elim
          · refine mem_union_right _ (mem_union_left _ ?_)
            have hx1W : x1 ∈ WV := h2' ▸ hp.2.1
            have hpEq : p = (a1, x1) := Prod.ext h1 h2'
            simp [hx1W, hpEq]
        · rcases hout_a2 p.2 (h1 ▸ hp.2.2) with h2' | h2'
          · exact ((Finset.mem_compl.mp (hWVsub hp.2.1)) (by simp [A, h2'])).elim
          · refine mem_union_right _ (mem_union_right _ ?_)
            have hx2W : x2 ∈ WV := h2' ▸ hp.2.1
            have hpEq : p = (a2, x2) := Prod.ext h1 h2'
            simp [hx2W, hpEq]
    have h0iff : Disjoint W {x0'} ↔ x0 ∉ WV := by
      rw [Finset.disjoint_singleton_right]
      constructor
      · intro h hm; obtain ⟨q, hqW, hqv⟩ := mem_image.mp hm; exact h ((Subtype.ext hqv : q = x0') ▸ hqW)
      · intro h hm; exact h (mem_image.mpr ⟨x0', hm, rfl⟩)
    have h12iff : Disjoint W {x1', x2'} ↔ x1 ∉ WV ∧ x2 ∉ WV := by
      simp only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
      constructor
      · rintro ⟨h1, h2'⟩
        exact ⟨fun hm => by obtain ⟨q, hqW, hqv⟩ := mem_image.mp hm; exact h1 ((Subtype.ext hqv : q = x1') ▸ hqW),
               fun hm => by obtain ⟨q, hqW, hqv⟩ := mem_image.mp hm; exact h2' ((Subtype.ext hqv : q = x2') ▸ hqW)⟩
      · rintro ⟨h1, h2'⟩
        exact ⟨fun hm => h1 (mem_image.mpr ⟨x1', hm, rfl⟩),
               fun hm => h2' (mem_image.mpr ⟨x2', hm, rfl⟩)⟩
    have hU := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hU2 := Finset.card_union_le
      (if x0 ∈ WV then ({(a0, x0)} : Finset (V × V)) else ∅)
      ((if x1 ∈ WV then {(a1, x1)} else ∅) ∪ (if x2 ∈ WV then {(a2, x2)} else ∅))
    have hU3 := Finset.card_union_le
      (if x1 ∈ WV then ({(a1, x1)} : Finset (V × V)) else ∅)
      (if x2 ∈ WV then {(a2, x2)} else ∅)
    have hcut_bd : (inCut G WV).card ≤
        (((Y \ WV) ×ˢ WV).filter (fun p => G.Adj p.1 p.2)).card +
        (if x0 ∈ WV then 1 else 0) + (if x1 ∈ WV then 1 else 0) + (if x2 ∈ WV then 1 else 0) := by
      by_cases c0 : x0 ∈ WV <;> by_cases c1 : x1 ∈ WV <;> by_cases c2 : x2 ∈ WV <;>
        simp only [c0, c1, c2, ↓reduceIte, card_singleton, card_empty, empty_union, union_empty] at hU hU2 hU3 ⊢ <;> omega
    change 2 ≤ (((Y \ WV) ×ˢ WV).filter (fun p => G.Adj p.1 p.2)).card +
      (if Disjoint W {x0'} then 0 else 1) + (if Disjoint W {x1', x2'} then 0 else 1)
    rcases hxord with hne12x | ⟨heq01, heq12⟩
    · by_cases hW2 : 2 ≤ WV.card
      · have h3 := noNontrivTwoCut_inCut hno WV hW2 (by omega)
        simp only [h0iff, h12iff]
        exact lovasz_arith_three _ _ (x0 ∈ WV) (x1 ∈ WV) (x2 ∈ WV) hcut_bd (Or.inl h3)
      · have hW1 : WV.card = 1 := by
          have := Finset.card_pos.mpr hWVne; omega
        have h2' := isKArcStrong_two_inCut h2 WV hWVne hWVnu
        have hnotboth : ¬ (x1 ∈ WV ∧ x2 ∈ WV) := by
          rintro ⟨h1, h2''⟩
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hW1
          rw [hz, mem_singleton] at h1 h2''
          exact hne12x (h1.trans h2''.symm)
        simp only [h0iff, h12iff]
        exact lovasz_arith_three _ _ (x0 ∈ WV) (x1 ∈ WV) (x2 ∈ WV) hcut_bd (Or.inr ⟨h2', hnotboth⟩)
    · subst heq01; subst heq12
      have h2' := isKArcStrong_two_inCut h2 WV hWVne hWVnu
      simp only [h0iff, h12iff]
      exact lovasz_arith_eq _ _ (x0 ∈ WV) hcut_bd h2')
  -- Helper: check disjointness and strong connectivity for any choice of Y -> A return arcs R0, R1
  have finish_from_returns : ∀ (R0 R1 : Finset (V × V)),
      R0 ⊆ Y ×ˢ A → R1 ⊆ Y ×ˢ A → Disjoint R0 R1 →
      (∀ p ∈ R0, G.Adj p.1 p.2) → (∀ p ∈ R1, G.Adj p.1 p.2) →
      IsStrong (ofArcs (liftArcs B0.arcs ∪ {(a1, a2), (a2, a0), (a0, x0)} ∪ R0)) →
      IsStrong (ofArcs (liftArcs B1.arcs ∪ {(a0, a1), (a1, x1), (a2, x2)} ∪ R1)) →
      HasSAD G := by
    intro R0 R1 hR0sub hR1sub hRdisj hR0adj hR1adj hs0 hs1
    let P0 : Finset (V × V) := {(a1, a2), (a2, a0), (a0, x0)}
    let P1 : Finset (V × V) := {(a0, a1), (a1, x1), (a2, x2)}
    have hPdisj : Disjoint P0 P1 := by
      rw [Finset.disjoint_left]
      intro p hp0 hp1
      simp only [P0, P1, mem_insert, mem_singleton] at hp0 hp1
      rcases hp0 with rfl | rfl | rfl <;> rcases hp1 with h | h | h <;> cases h
      all_goals solve
        | exact hne01 rfl | exact hne01.symm rfl | exact hne12 rfl | exact hne12.symm rfl
        | exact hne20 rfl | exact hne20.symm rfl
        | (apply hx0Y; simp) | (apply hx1Y; simp) | (apply hx2Y; simp)
    have hYA_disj : Disjoint Y A := disjoint_compl_left
    have hP0_1 : ∀ p ∈ P0, p.1 ∈ A := by
      intro p hp; simp only [P0, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> simp [A]
    have hP1_1 : ∀ p ∈ P1, p.1 ∈ A := by
      intro p hp; simp only [P1, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> simp [A]
    have hB0_m : ∀ p ∈ liftArcs B0.arcs, p.1 ∈ Y ∧ p.2 ∈ Y := fun p hp => (liftArcs_adj B0.sub p hp).2
    have hB1_m : ∀ p ∈ liftArcs B1.arcs, p.1 ∈ Y ∧ p.2 ∈ Y := fun p hp => (liftArcs_adj B1.sub p hp).2
    have hR0_m : ∀ p ∈ R0, p.1 ∈ Y ∧ p.2 ∈ A := fun p hp => mem_product.mp (hR0sub hp)
    have hR1_m : ∀ p ∈ R1, p.1 ∈ Y ∧ p.2 ∈ A := fun p hp => mem_product.mp (hR1sub hp)
    have hdisj_q : ∀ {U W : Finset (V × V)} (Q1 Q2 : V × V → Prop),
        (∀ p ∈ U, Q1 p) → (∀ p ∈ W, Q2 p) → (∀ p, Q1 p → Q2 p → False) → Disjoint U W := by
      intro U W Q1 Q2 hU hW hQW; rw [Finset.disjoint_left]; intro p hu hw; exact hQW p (hU p hu) (hW p hw)
    refine hasSAD_of_disjoint_sets (liftArcs B0.arcs ∪ P0 ∪ R0) (liftArcs B1.arcs ∪ P1 ∪ R1)
      ?_ ?_ ?_ hs0 hs1
    · intro p hp
      simp only [mem_union, P0, mem_insert, mem_singleton] at hp
      rcases hp with (h | rfl | rfl | rfl) | h
      · exact (liftArcs_adj B0.sub p h).1
      · exact ha12
      · exact ha20
      · exact hx0
      · exact hR0adj p h
    · intro p hp
      simp only [mem_union, P1, mem_insert, mem_singleton] at hp
      rcases hp with (h | rfl | rfl | rfl) | h
      · exact (liftArcs_adj B1.sub p h).1
      · exact ha01
      · exact hx1
      · exact hx2
      · exact hR1adj p h
    · simp only [Finset.disjoint_union_left]
      simp only [Finset.disjoint_union_right]
      repeat' constructor
      · exact liftArcs_disjoint hB_disj
      · exact hdisj_q _ _ hB0_m hP1_1 fun p a b => Finset.disjoint_left.mp hYA_disj a.1 b
      · exact hdisj_q _ _ hB0_m hR1_m fun p a b => Finset.disjoint_left.mp hYA_disj a.2 b.2
      · exact hdisj_q _ _ hP0_1 hB1_m fun p a b => Finset.disjoint_left.mp hYA_disj b.1 a
      · exact hPdisj
      · exact hdisj_q _ _ hP0_1 hR1_m fun p a b => Finset.disjoint_left.mp hYA_disj b.1 a
      · exact hdisj_q _ _ hR0_m hB1_m fun p a b => Finset.disjoint_left.mp hYA_disj b.2 a.2
      · exact hdisj_q _ _ hR0_m hP1_1 fun p a b => Finset.disjoint_left.mp hYA_disj a.1 b
      · exact hRdisj
  -- Helper: B0 reachability from x0, and B1 reachability from {x1, x2}
  have hB0_reach : ∀ {C : Finset (V × V)}, liftArcs B0.arcs ⊆ C →
      ∀ y ∈ Y, Relation.ReflTransGen (ofArcs C).Adj x0 y := by
    intro C hC y hy
    obtain ⟨r, hr, hrv⟩ := B0.reach ⟨y, hy⟩
    have hre : r = x0' := mem_singleton.mp hr
    subst hre
    exact liftArcs_reach hC hrv
  have hB1_reach : ∀ {C : Finset (V × V)}, liftArcs B1.arcs ⊆ C →
      ∀ y ∈ Y, Relation.ReflTransGen (ofArcs C).Adj x1 y ∨ Relation.ReflTransGen (ofArcs C).Adj x2 y := by
    intro C hC y hy
    obtain ⟨r, hr, hrv⟩ := B1.reach ⟨y, hy⟩
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Or.inl (liftArcs_reach hC hrv)
    · exact Or.inr (liftArcs_reach hC hrv)
  have hmemA_cases : ∀ w : V, w ∈ Y ∨ w = a0 ∨ w = a1 ∨ w = a2 := fun w => by
    by_cases hw : w ∈ Y
    · exact Or.inl hw
    · have : w ∈ A := by simpa [Y] using hw
      simpa [A] using Or.inr this
  -- 4 subcases based on equalities among x0, x1, x2!
  by_cases h01 : x0 = x1
  · by_cases h12 : x1 = x2
    · -- Subcase (i): x0 = x1 = x2
      subst h01; subst h12
      let Y' := Y.erase x0
      have hY'ne : Y'.Nonempty := by
        rw [← Finset.card_pos, card_erase_of_mem hx0m]; omega
      obtain ⟨ys, hysm⟩ := hY'ne
      have hysY : ys ∈ Y := (mem_erase.mp hysm).2
      have hysne : ys ≠ x0 := (mem_erase.mp hysm).1
      let R0 : Finset (V × V) := Y'.image (fun y => (y, a1))
      let R1 : Finset (V × V) := Y'.image (fun y => (y, a0)) ∪ Y'.image (fun y => (y, a2))
      refine finish_from_returns R0 R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro p hp; obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨(mem_erase.mp hy).2, by simp [A]⟩
      · intro p hp; rcases mem_union.mp hp with h | h <;>
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
          exact mem_product.mpr ⟨(mem_erase.mp hy).2, by simp [A]⟩
      · rw [Finset.disjoint_left]; intro p hp0 hp1
        obtain ⟨y, _, rfl⟩ := mem_image.mp hp0
        rcases mem_union.mp hp1 with h | h <;>
        · obtain ⟨y', _, heq⟩ := mem_image.mp h
          have h2' := (Prod.mk.inj heq).2
          first | exact hne01 h2' | exact hne12.symm h2'
      · intro p hp; obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
        exact hy_a1 y (mem_erase.mp hy).2 (mem_erase.mp hy).1
      · intro p hp; rcases mem_union.mp hp with h | h
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
          exact hy_a0 y (mem_erase.mp hy).2 (mem_erase.mp hy).1
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
          exact hy_a2 y (mem_erase.mp hy).2 (mem_erase.mp hy).1
      · -- Color 0 strong via hub x0
        let C0 := liftArcs B0.arcs ∪ {(a1, a2), (a2, a0), (a0, x0)} ∪ R0
        have hB : liftArcs B0.arcs ⊆ C0 := subset_union_left.trans subset_union_left
        have e12 : (ofArcs C0).Adj a1 a2 := by simp [ofArcs, C0]
        have e20 : (ofArcs C0).Adj a2 a0 := by simp [ofArcs, C0]
        have e0x : (ofArcs C0).Adj a0 x0 := by simp [ofArcs, C0]
        have hya1 : ∀ y ∈ Y', (ofArcs C0).Adj y a1 := fun y hy => by
          exact subset_union_right (mem_image.mpr ⟨y, hy, rfl⟩)
        have hx0_a1 : Relation.ReflTransGen (ofArcs C0).Adj x0 a1 :=
          (hB0_reach hB ys hysY).tail (hya1 ys hysm)
        refine isStrong_of_hub x0 (fun w => ?_) (fun w => ?_)
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · exact hB0_reach hB w hw
          · exact (hx0_a1.tail e12).tail e20
          · exact hx0_a1
          · exact hx0_a1.tail e12
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · by_cases hwx : w = x0
            · subst hwx; exact .refl
            · exact (((Relation.ReflTransGen.single (hya1 w (mem_erase.mpr ⟨hwx, hw⟩))).tail e12).tail e20).tail e0x
          · exact .single e0x
          · exact ((Relation.ReflTransGen.single e12).tail e20).tail e0x
          · exact (Relation.ReflTransGen.single e20).tail e0x
      · -- Color 1 strong via hub x0
        let C1 := liftArcs B1.arcs ∪ {(a0, a1), (a1, x0), (a2, x0)} ∪ R1
        have hB : liftArcs B1.arcs ⊆ C1 := subset_union_left.trans subset_union_left
        have e01 : (ofArcs C1).Adj a0 a1 := by simp [ofArcs, C1]
        have e1x : (ofArcs C1).Adj a1 x0 := by simp [ofArcs, C1]
        have e2x : (ofArcs C1).Adj a2 x0 := by simp [ofArcs, C1]
        have hya0 : ∀ y ∈ Y', (ofArcs C1).Adj y a0 := fun y hy =>
          subset_union_right (mem_union_left _ (mem_image.mpr ⟨y, hy, rfl⟩))
        have hya2 : ∀ y ∈ Y', (ofArcs C1).Adj y a2 := fun y hy =>
          subset_union_right (mem_union_right _ (mem_image.mpr ⟨y, hy, rfl⟩))
        have hx0_Y : ∀ y ∈ Y, Relation.ReflTransGen (ofArcs C1).Adj x0 y := fun y hy => by
          rcases hB1_reach hB y hy with h | h <;> exact h
        have hx0_a0 : Relation.ReflTransGen (ofArcs C1).Adj x0 a0 :=
          (hx0_Y ys hysY).tail (hya0 ys hysm)
        refine isStrong_of_hub x0 (fun w => ?_) (fun w => ?_)
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · exact hx0_Y w hw
          · exact hx0_a0
          · exact hx0_a0.tail e01
          · exact (hx0_Y ys hysY).tail (hya2 ys hysm)
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · by_cases hwx : w = x0
            · subst hwx; exact .refl
            · exact ((Relation.ReflTransGen.single (hya0 w (mem_erase.mpr ⟨hwx, hw⟩))).tail e01).tail e1x
          · exact (Relation.ReflTransGen.single e01).tail e1x
          · exact .single e1x
          · exact .single e2x
    · -- Subcase (ii): x0 = x1 ≠ x2
      subst h01
      let Y' := Y.erase x0
      let R0 : Finset (V × V) := Y'.image (fun y => (y, a1))
      let R1 : Finset (V × V) := insert (x0, a2) (Y'.image (fun y => (y, a0)))
      refine finish_from_returns R0 R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro p hp; obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨(mem_erase.mp hy).2, by simp [A]⟩
      · intro p hp; rcases mem_insert.mp hp with rfl | h
        · exact mem_product.mpr ⟨hx0m, by simp [A]⟩
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
          exact mem_product.mpr ⟨(mem_erase.mp hy).2, by simp [A]⟩
      · rw [Finset.disjoint_left]; intro p hp0 hp1
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hp0
        rcases mem_insert.mp hp1 with heq | h
        · exact hne12 (Prod.mk.inj heq).2
        · obtain ⟨y', _, heq⟩ := mem_image.mp h
          exact hne01 (Prod.mk.inj heq).2
      · intro p hp; obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
        exact hy_a1 y (mem_erase.mp hy).2 (mem_erase.mp hy).1
      · intro p hp; rcases mem_insert.mp hp with rfl | h
        · exact hy_a2 x0 hx0m h12
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
          exact hy_a0 y (mem_erase.mp hy).2 (mem_erase.mp hy).1
      · -- Color 0 strong via hub x0 (using x2 ∈ Y'!)
        let C0 := liftArcs B0.arcs ∪ {(a1, a2), (a2, a0), (a0, x0)} ∪ R0
        have hB : liftArcs B0.arcs ⊆ C0 := subset_union_left.trans subset_union_left
        have e12 : (ofArcs C0).Adj a1 a2 := by simp [ofArcs, C0]
        have e20 : (ofArcs C0).Adj a2 a0 := by simp [ofArcs, C0]
        have e0x : (ofArcs C0).Adj a0 x0 := by simp [ofArcs, C0]
        have hya1 : ∀ y ∈ Y', (ofArcs C0).Adj y a1 := fun y hy =>
          subset_union_right (mem_image.mpr ⟨y, hy, rfl⟩)
        have hx2m' : x2 ∈ Y' := mem_erase.mpr ⟨Ne.symm h12, hx2m⟩
        have hx0_a1 : Relation.ReflTransGen (ofArcs C0).Adj x0 a1 :=
          (hB0_reach hB x2 hx2m).tail (hya1 x2 hx2m')
        refine isStrong_of_hub x0 (fun w => ?_) (fun w => ?_)
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · exact hB0_reach hB w hw
          · exact (hx0_a1.tail e12).tail e20
          · exact hx0_a1
          · exact hx0_a1.tail e12
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · by_cases hwx : w = x0
            · subst hwx; exact .refl
            · exact (((Relation.ReflTransGen.single (hya1 w (mem_erase.mpr ⟨hwx, hw⟩))).tail e12).tail e20).tail e0x
          · exact .single e0x
          · exact ((Relation.ReflTransGen.single e12).tail e20).tail e0x
          · exact (Relation.ReflTransGen.single e20).tail e0x
      · -- Color 1 strong via hub a0 (5-cycle a0 -> a1 -> x0 -> a2 -> x2 -> a0!)
        let C1 := liftArcs B1.arcs ∪ {(a0, a1), (a1, x0), (a2, x2)} ∪ R1
        have hB : liftArcs B1.arcs ⊆ C1 := subset_union_left.trans subset_union_left
        have e01 : (ofArcs C1).Adj a0 a1 := by simp [ofArcs, C1]
        have e1x0 : (ofArcs C1).Adj a1 x0 := by simp [ofArcs, C1]
        have ex0a2 : (ofArcs C1).Adj x0 a2 := subset_union_right (mem_insert_self _ _)
        have ea2x2 : (ofArcs C1).Adj a2 x2 := by simp [ofArcs, C1]
        have hya0 : ∀ y ∈ Y', (ofArcs C1).Adj y a0 := fun y hy =>
          subset_union_right (mem_insert_of_mem (mem_image.mpr ⟨y, hy, rfl⟩))
        have ex2a0 : (ofArcs C1).Adj x2 a0 := hya0 x2 (mem_erase.mpr ⟨Ne.symm h12, hx2m⟩)
        have ha0_x0 : Relation.ReflTransGen (ofArcs C1).Adj a0 x0 := (Relation.ReflTransGen.single e01).tail e1x0
        have ha0_a2 : Relation.ReflTransGen (ofArcs C1).Adj a0 a2 := ha0_x0.tail ex0a2
        have ha0_x2 : Relation.ReflTransGen (ofArcs C1).Adj a0 x2 := ha0_a2.tail ea2x2
        have hx0_a0 : Relation.ReflTransGen (ofArcs C1).Adj x0 a0 :=
          ((Relation.ReflTransGen.single ex0a2).tail ea2x2).tail ex2a0
        refine isStrong_of_hub a0 (fun w => ?_) (fun w => ?_)
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · rcases hB1_reach hB w hw with h | h
            · exact ha0_x0.trans h
            · exact ha0_x2.trans h
          · exact .refl
          · exact .single e01
          · exact ha0_a2
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · by_cases hwx : w = x0
            · subst hwx; exact hx0_a0
            · exact .single (hya0 w (mem_erase.mpr ⟨hwx, hw⟩))
          · exact .refl
          · exact Relation.ReflTransGen.head e1x0 hx0_a0
          · exact (Relation.ReflTransGen.single ea2x2).tail ex2a0
  · by_cases h02 : x0 = x2
    · -- Subcase (iii): x0 = x2 ≠ x1
      subst h02
      have hYrem : (Y \ {x0, x1}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have hc := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he)).trans Finset.card_le_two
        omega
      obtain ⟨ys, hysm⟩ := hYrem
      have hysY : ys ∈ Y := (mem_sdiff.mp hysm).1
      have hys0 : ys ≠ x0 := fun h => (mem_sdiff.mp hysm).2 (by simp [h])
      have hys1 : ys ≠ x1 := fun h => (mem_sdiff.mp hysm).2 (by simp [h])
      let Yrem := Y \ {x0, x1}
      let R0 : Finset (V × V) := insert (x1, a0) (Yrem.image (fun y => (y, a1)))
      let R1 : Finset (V × V) := insert (x0, a1) (insert (x1, a2) (Yrem.image (fun y => (y, a0))))
      refine finish_from_returns R0 R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro p hp; rcases mem_insert.mp hp with rfl | h
        · exact mem_product.mpr ⟨hx1m, by simp [A]⟩
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
          exact mem_product.mpr ⟨(mem_sdiff.mp hy).1, by simp [A]⟩
      · intro p hp; rcases mem_insert.mp hp with rfl | h
        · exact mem_product.mpr ⟨hx0m, by simp [A]⟩
        · rcases mem_insert.mp h with rfl | h'
          · exact mem_product.mpr ⟨hx1m, by simp [A]⟩
          · obtain ⟨y, hy, rfl⟩ := mem_image.mp h'
            exact mem_product.mpr ⟨(mem_sdiff.mp hy).1, by simp [A]⟩
      · rw [Finset.disjoint_left]; intro p hp0 hp1
        rcases mem_insert.mp hp0 with rfl | h0
        · rcases mem_insert.mp hp1 with heq | h1
          · exact hne01 (Prod.mk.inj heq).2
          · rcases mem_insert.mp h1 with heq | h2'
            · exact hne20.symm (Prod.mk.inj heq).2
            · obtain ⟨y, hy, heq⟩ := mem_image.mp h2'
              exact (mem_sdiff.mp hy).2 (by simp [(Prod.mk.inj heq).1])
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp h0
          rcases mem_insert.mp hp1 with heq | h1
          · exact (mem_sdiff.mp hy).2 (by simp [(Prod.mk.inj heq).1])
          · rcases mem_insert.mp h1 with heq | h2'
            · exact hne12 (Prod.mk.inj heq).2
            · obtain ⟨_, _, heq⟩ := mem_image.mp h2'
              exact hne01 (Prod.mk.inj heq).2
      · intro p hp; rcases mem_insert.mp hp with rfl | h
        · exact hy_a0 x1 hx1m (Ne.symm h01)
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
          exact hy_a1 y (mem_sdiff.mp hy).1 (fun h' => (mem_sdiff.mp hy).2 (by simp [h']))
      · intro p hp; rcases mem_insert.mp hp with rfl | h
        · exact hy_a1 x0 hx0m h01
        · rcases mem_insert.mp h with rfl | h'
          · exact hy_a2 x1 hx1m (Ne.symm h01)
          · obtain ⟨y, hy, rfl⟩ := mem_image.mp h'
            exact hy_a0 y (mem_sdiff.mp hy).1 (fun h'' => (mem_sdiff.mp hy).2 (by simp [h'']))
      · -- Color 0 strong via hub x0
        let C0 := liftArcs B0.arcs ∪ {(a1, a2), (a2, a0), (a0, x0)} ∪ R0
        have hB : liftArcs B0.arcs ⊆ C0 := subset_union_left.trans subset_union_left
        have e12 : (ofArcs C0).Adj a1 a2 := by simp [ofArcs, C0]
        have e20 : (ofArcs C0).Adj a2 a0 := by simp [ofArcs, C0]
        have e0x : (ofArcs C0).Adj a0 x0 := by simp [ofArcs, C0]
        have ex1a0 : (ofArcs C0).Adj x1 a0 := subset_union_right (mem_insert_self _ _)
        have hya1 : ∀ y ∈ Yrem, (ofArcs C0).Adj y a1 := fun y hy =>
          subset_union_right (mem_insert_of_mem (mem_image.mpr ⟨y, hy, rfl⟩))
        have hx0_a1 : Relation.ReflTransGen (ofArcs C0).Adj x0 a1 :=
          (hB0_reach hB ys hysY).tail (hya1 ys hysm)
        refine isStrong_of_hub x0 (fun w => ?_) (fun w => ?_)
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · exact hB0_reach hB w hw
          · exact (hx0_a1.tail e12).tail e20
          · exact hx0_a1
          · exact hx0_a1.tail e12
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · by_cases hwx0 : w = x0
            · subst hwx0; exact .refl
            · by_cases hwx1 : w = x1
              · subst hwx1; exact (Relation.ReflTransGen.single ex1a0).tail e0x
              · have hwm : w ∈ Yrem := mem_sdiff.mpr ⟨hw, by simp [hwx0, hwx1]⟩
                exact (((Relation.ReflTransGen.single (hya1 w hwm)).tail e12).tail e20).tail e0x
          · exact .single e0x
          · exact ((Relation.ReflTransGen.single e12).tail e20).tail e0x
          · exact (Relation.ReflTransGen.single e20).tail e0x
      · -- Color 1 strong via hub a1 (4-cycle a1 -> x1 -> a2 -> x0 -> a1, plus ys -> a0 -> a1)
        let C1 := liftArcs B1.arcs ∪ {(a0, a1), (a1, x1), (a2, x0)} ∪ R1
        have hB : liftArcs B1.arcs ⊆ C1 := subset_union_left.trans subset_union_left
        have e01 : (ofArcs C1).Adj a0 a1 := by simp [ofArcs, C1]
        have e1x1 : (ofArcs C1).Adj a1 x1 := by simp [ofArcs, C1]
        have ex1a2 : (ofArcs C1).Adj x1 a2 := subset_union_right (mem_insert_of_mem (mem_insert_self _ _))
        have ea2x0 : (ofArcs C1).Adj a2 x0 := by simp [ofArcs, C1]
        have ex0a1 : (ofArcs C1).Adj x0 a1 := subset_union_right (mem_insert_self _ _)
        have hya0 : ∀ y ∈ Yrem, (ofArcs C1).Adj y a0 := fun y hy =>
          subset_union_right (mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨y, hy, rfl⟩)))
        have ha1_a2 : Relation.ReflTransGen (ofArcs C1).Adj a1 a2 :=
          (Relation.ReflTransGen.single e1x1).tail ex1a2
        have ha1_x0 : Relation.ReflTransGen (ofArcs C1).Adj a1 x0 := ha1_a2.tail ea2x0
        have ha1_Y : ∀ y ∈ Y, Relation.ReflTransGen (ofArcs C1).Adj a1 y := fun y hy => by
          rcases hB1_reach hB y hy with h | h
          · exact (Relation.ReflTransGen.single e1x1).trans h
          · exact ha1_x0.trans h
        refine isStrong_of_hub a1 (fun w => ?_) (fun w => ?_)
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · exact ha1_Y w hw
          · exact (ha1_Y ys hysY).tail (hya0 ys hysm)
          · exact .refl
          · exact ha1_a2
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · by_cases hwx0 : w = x0
            · subst hwx0; exact .single ex0a1
            · by_cases hwx1 : w = x1
              · subst hwx1; exact ((Relation.ReflTransGen.single ex1a2).tail ea2x0).tail ex0a1
              · have hwm : w ∈ Yrem := mem_sdiff.mpr ⟨hw, by simp [hwx0, hwx1]⟩
                exact (Relation.ReflTransGen.single (hya0 w hwm)).tail e01
          · exact .single e01
          · exact .refl
          · exact (Relation.ReflTransGen.single ea2x0).tail ex0a1
    · -- Subcase (iv): x0, x1, x2 pairwise distinct!
      have h12 : x1 ≠ x2 := by
        rcases hxord with h | ⟨h, _⟩
        · exact h
        · exact (h01 h).elim
      let Yrem := Y \ {x0, x1, x2}
      let R0 : Finset (V × V) := insert (x0, a1) (insert (x1, a0) (insert (x2, a1) (Yrem.image (fun y => (y, a1)))))
      let R1 : Finset (V × V) := insert (x0, a2) (insert (x1, a2) (insert (x2, a0) (Yrem.image (fun y => (y, a0)))))
      refine finish_from_returns R0 R1 ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [R0, mem_insert, mem_image, Yrem, mem_sdiff] at hp
        rcases hp with rfl | rfl | rfl | ⟨y, ⟨hy, _⟩, rfl⟩
        · exact mem_product.mpr ⟨hx0m, by simp [A]⟩
        · exact mem_product.mpr ⟨hx1m, by simp [A]⟩
        · exact mem_product.mpr ⟨hx2m, by simp [A]⟩
        · exact mem_product.mpr ⟨hy, by simp [A]⟩
      · intro p hp
        simp only [R1, mem_insert, mem_image, Yrem, mem_sdiff] at hp
        rcases hp with rfl | rfl | rfl | ⟨y, ⟨hy, _⟩, rfl⟩
        · exact mem_product.mpr ⟨hx0m, by simp [A]⟩
        · exact mem_product.mpr ⟨hx1m, by simp [A]⟩
        · exact mem_product.mpr ⟨hx2m, by simp [A]⟩
        · exact mem_product.mpr ⟨hy, by simp [A]⟩
      · rw [Finset.disjoint_left]; intro p hp0 hp1
        simp only [R0, R1, mem_insert, mem_image, Yrem, mem_sdiff] at hp0 hp1
        rcases hp0 with rfl | rfl | rfl | ⟨y, ⟨_, hyno⟩, rfl⟩ <;>
          rcases hp1 with heq | heq | heq | ⟨y', ⟨_, hy'no⟩, heq⟩ <;>
          cases heq
        all_goals first
          | exact hne01 rfl | exact hne01.symm rfl | exact hne12 rfl | exact hne12.symm rfl
          | exact hne20 rfl | exact hne20.symm rfl
          | exact h01 rfl | exact h01.symm rfl | exact h02 rfl | exact h02.symm rfl
          | exact h12 rfl | exact h12.symm rfl
          | exact hy'no (by simp)
      · intro p hp
        simp only [R0, mem_insert, mem_image, Yrem, mem_sdiff] at hp
        rcases hp with rfl | rfl | rfl | ⟨y, ⟨hy, hyno⟩, rfl⟩
        · exact hy_a1 x0 hx0m h01
        · exact hy_a0 x1 hx1m (Ne.symm h01)
        · exact hy_a1 x2 hx2m (Ne.symm h12)
        · exact hy_a1 y hy (fun h => hyno (by simp [h]))
      · intro p hp
        simp only [R1, mem_insert, mem_image, Yrem, mem_sdiff] at hp
        rcases hp with rfl | rfl | rfl | ⟨y, ⟨hy, hyno⟩, rfl⟩
        · exact hy_a2 x0 hx0m h02
        · exact hy_a2 x1 hx1m h12
        · exact hy_a0 x2 hx2m (Ne.symm h02)
        · exact hy_a0 y hy (fun h => hyno (by simp [h]))
      · -- Color 0 strong via hub x0
        let C0 := liftArcs B0.arcs ∪ {(a1, a2), (a2, a0), (a0, x0)} ∪ R0
        have hB : liftArcs B0.arcs ⊆ C0 := subset_union_left.trans subset_union_left
        have e12 : (ofArcs C0).Adj a1 a2 := by simp [ofArcs, C0]
        have e20 : (ofArcs C0).Adj a2 a0 := by simp [ofArcs, C0]
        have e0x : (ofArcs C0).Adj a0 x0 := by simp [ofArcs, C0]
        have ex0a1 : (ofArcs C0).Adj x0 a1 := subset_union_right (by simp [R0])
        have ex1a0 : (ofArcs C0).Adj x1 a0 := subset_union_right (by simp [R0])
        have ex2a1 : (ofArcs C0).Adj x2 a1 := subset_union_right (by simp [R0])
        have hya1 : ∀ y ∈ Yrem, (ofArcs C0).Adj y a1 := fun y hy =>
          subset_union_right (by simp [R0, hy])
        refine isStrong_of_hub x0 (fun w => ?_) (fun w => ?_)
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · exact hB0_reach hB w hw
          · exact ((Relation.ReflTransGen.single ex0a1).tail e12).tail e20
          · exact .single ex0a1
          · exact (Relation.ReflTransGen.single ex0a1).tail e12
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · by_cases hwx0 : w = x0
            · subst hwx0; exact .refl
            · by_cases hwx1 : w = x1
              · subst hwx1; exact (Relation.ReflTransGen.single ex1a0).tail e0x
              · by_cases hwx2 : w = x2
                · subst hwx2; exact (((Relation.ReflTransGen.single ex2a1).tail e12).tail e20).tail e0x
                · have hwm : w ∈ Yrem := mem_sdiff.mpr ⟨hw, by simp [hwx0, hwx1, hwx2]⟩
                  exact (((Relation.ReflTransGen.single (hya1 w hwm)).tail e12).tail e20).tail e0x
          · exact .single e0x
          · exact ((Relation.ReflTransGen.single e12).tail e20).tail e0x
          · exact (Relation.ReflTransGen.single e20).tail e0x
      · -- Color 1 strong via hub a0 (5-cycle a0 -> a1 -> x1 -> a2 -> x2 -> a0)
        let C1 := liftArcs B1.arcs ∪ {(a0, a1), (a1, x1), (a2, x2)} ∪ R1
        have hB : liftArcs B1.arcs ⊆ C1 := subset_union_left.trans subset_union_left
        have e01 : (ofArcs C1).Adj a0 a1 := by simp [ofArcs, C1]
        have e1x1 : (ofArcs C1).Adj a1 x1 := by simp [ofArcs, C1]
        have ex1a2 : (ofArcs C1).Adj x1 a2 := subset_union_right (by simp [R1])
        have ea2x2 : (ofArcs C1).Adj a2 x2 := by simp [ofArcs, C1]
        have ex2a0 : (ofArcs C1).Adj x2 a0 := subset_union_right (by simp [R1])
        have ex0a2 : (ofArcs C1).Adj x0 a2 := subset_union_right (by simp [R1])
        have hya0 : ∀ y ∈ Yrem, (ofArcs C1).Adj y a0 := fun y hy =>
          subset_union_right (by simp [R1, hy])
        have ha0_x1 : Relation.ReflTransGen (ofArcs C1).Adj a0 x1 := (Relation.ReflTransGen.single e01).tail e1x1
        have ha0_a2 : Relation.ReflTransGen (ofArcs C1).Adj a0 a2 := ha0_x1.tail ex1a2
        have ha0_x2 : Relation.ReflTransGen (ofArcs C1).Adj a0 x2 := ha0_a2.tail ea2x2
        refine isStrong_of_hub a0 (fun w => ?_) (fun w => ?_)
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · rcases hB1_reach hB w hw with h | h
            · exact ha0_x1.trans h
            · exact ha0_x2.trans h
          · exact .refl
          · exact .single e01
          · exact ha0_a2
        · rcases hmemA_cases w with hw | rfl | rfl | rfl
          · by_cases hwx0 : w = x0
            · subst hwx0; exact ((Relation.ReflTransGen.single ex0a2).tail ea2x2).tail ex2a0
            · by_cases hwx1 : w = x1
              · subst hwx1; exact ((Relation.ReflTransGen.single ex1a2).tail ea2x2).tail ex2a0
              · by_cases hwx2 : w = x2
                · subst hwx2; exact .single ex2a0
                · have hwm : w ∈ Yrem := mem_sdiff.mpr ⟨hw, by simp [hwx0, hwx1, hwx2]⟩
                  exact .single (hya0 w hwm)
          · exact .refl
          · exact (((Relation.ReflTransGen.single e1x1).tail ex1a2).tail ea2x2).tail ex2a0
          · exact (Relation.ReflTransGen.single ea2x2).tail ex2a0

/-- Rotate the 3-cycle if needed to ensure `x1 ≠ x2 ∨ (x0 = x1 ∧ x1 = x2)`. -/
private lemma case4_cycle3 {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) (h2 : IsKArcStrong G 2) (hno : NoNontrivTwoCut G)
    (a0 a1 a2 x0 x1 x2 : V)
    (ha01 : G.Adj a0 a1) (ha12 : G.Adj a1 a2) (ha20 : G.Adj a2 a0)
    (hx0 : G.Adj a0 x0) (hx1 : G.Adj a1 x1) (hx2 : G.Adj a2 x2)
    (hx0Y : x0 ∉ ({a0, a1, a2} : Finset V))
    (hx1Y : x1 ∉ ({a0, a1, a2} : Finset V))
    (hx2Y : x2 ∉ ({a0, a1, a2} : Finset V))
    (hd0 : outDeg G a0 = 2) (hd1 : outDeg G a1 = 2) (hd2 : outDeg G a2 = 2)
    (hY3 : 3 ≤ ({a0, a1, a2}ᶜ : Finset V).card) : HasSAD G := by
  by_cases h12 : x1 ≠ x2
  · exact case4_cycle3_oriented hT h2 hno a0 a1 a2 x0 x1 x2 ha01 ha12 ha20 hx0 hx1 hx2
      hx0Y hx1Y hx2Y hd0 hd1 hd2 hY3 (Or.inl h12)
  · push Not at h12
    by_cases h01 : x0 = x1
    · exact case4_cycle3_oriented hT h2 hno a0 a1 a2 x0 x1 x2 ha01 ha12 ha20 hx0 hx1 hx2
        hx0Y hx1Y hx2Y hd0 hd1 hd2 hY3 (Or.inr ⟨h01, h12⟩)
    · -- Rotate (a0, a1, a2) -> (a1, a2, a0), (x0, x1, x2) -> (x1, x2, x0): now x2 ≠ x0!
      have hset : ({a1, a2, a0} : Finset V) = {a0, a1, a2} := by ext z; simp [or_comm, or_left_comm]
      exact case4_cycle3_oriented hT h2 hno a1 a2 a0 x1 x2 x0 ha12 ha20 ha01 hx1 hx2 hx0
        (hset ▸ hx1Y) (hset ▸ hx2Y) (hset ▸ hx0Y) hd1 hd2 hd0 (hset ▸ hY3)
        (Or.inl (h12 ▸ Ne.symm h01))

open scoped Classical in
/-- 3-out-neighbor swap at root `x0'` of `B1`: ensures `x0'` has an out-arc in `Y` outside `B1'`. -/
private lemma swap_root_outarc {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) (Y : Finset V) (x0' x1' : ↥Y)
    (B0 : OutForest (indArcs G Y) {x0', x1'})
    (B1 : OutForest (indArcs G Y) {x0'})
    (hdisj : Disjoint B0.arcs B1.arcs)
    (h3out : 3 ≤ (univ.filter (fun z : ↥Y => G.Adj x0'.val z.val)).card) :
    ∃ B1' : OutForest (indArcs G Y) {x0'},
      Disjoint B0.arcs B1'.arcs ∧ ∃ z : ↥Y, G.Adj x0'.val z.val ∧ (x0', z) ∉ B1'.arcs := by
  classical
  by_cases hex : ∃ z : ↥Y, G.Adj x0'.val z.val ∧ (x0', z) ∉ B1.arcs
  · exact ⟨B1, hdisj, hex⟩
  · push Not at hex
    let Out := univ.filter (fun z : ↥Y => G.Adj x0'.val z.val)
    have hOut_pos : 0 < Out.card := by dsimp only [Out]; omega
    obtain ⟨z1, hz1⟩ := Finset.card_pos.mp hOut_pos
    have h2 : 1 < (Out.erase z1).card := by rw [card_erase_of_mem hz1]; dsimp only [Out]; omega
    obtain ⟨z2, hz2e, z3, hz3e, hz23⟩ := Finset.one_lt_card.mp h2
    have hz2 : z2 ∈ Out := (mem_erase.mp hz2e).2
    have hz3 : z3 ∈ Out := (mem_erase.mp hz3e).2
    have hz12 : z1 ≠ z2 := (mem_erase.mp hz2e).1.symm
    have hz13 : z1 ≠ z3 := (mem_erase.mp hz3e).1.symm
    have ha1 : G.Adj x0'.val z1.val := (mem_filter.mp hz1).2
    have ha2 : G.Adj x0'.val z2.val := (mem_filter.mp hz2).2
    have ha3 : G.Adj x0'.val z3.val := (mem_filter.mp hz3).2
    have hb1 : (x0', z1) ∈ B1.arcs := hex z1 ha1
    have hb2 : (x0', z2) ∈ B1.arcs := hex z2 ha2
    have hb3 : (x0', z3) ∈ B1.arcs := hex z3 ha3
    -- Among {z1, z2, z3}, some tournament arc (u, v) is NOT in B0.arcs!
    have hex_uv : ∃ u v : ↥Y, u ∈ ({z1, z2, z3} : Finset ↥Y) ∧ v ∈ ({z1, z2, z3} : Finset ↥Y) ∧
        u ≠ v ∧ G.Adj u.val v.val ∧ (u, v) ∉ B0.arcs := by
      by_contra hnone
      push Not at hnone
      have hdir : ∀ a b : ↥Y, a ∈ ({z1, z2, z3} : Finset ↥Y) → b ∈ ({z1, z2, z3} : Finset ↥Y) →
          a ≠ b → (a, b) ∈ B0.arcs ∨ (b, a) ∈ B0.arcs := fun a b ha hb hab => by
        by_cases h : G.Adj a.val b.val
        · exact Or.inl (hnone a b ha hb hab h)
        · exact Or.inr (hnone b a hb ha hab.symm ((hT.2 b.val a.val (fun he => hab (Subtype.ext he.symm))).mpr h))
      have h12 := hdir z1 z2 (by simp) (by simp) hz12
      have h23 := hdir z2 z3 (by simp) (by simp) hz23
      have h31 := hdir z3 z1 (by simp) (by simp) hz13.symm
      rcases h12 with e12 | e21 <;> rcases h23 with e23 | e32 <;> rcases h31 with e31 | e13
      · have o1 := B0.acyclic _ e12; have o2 := B0.acyclic _ e23; have o3 := B0.acyclic _ e31
        dsimp only at o1 o2 o3; omega
      · exact hz12 (Prod.mk.inj (B0.unique_in _ e13 _ e23 rfl)).1
      · exact hz13 (Prod.mk.inj (B0.unique_in _ e12 _ e32 rfl)).1
      · exact hz13 (Prod.mk.inj (B0.unique_in _ e12 _ e32 rfl)).1
      · exact hz23 (Prod.mk.inj (B0.unique_in _ e21 _ e31 rfl)).1
      · exact hz12 (Prod.mk.inj (B0.unique_in _ e13 _ e23 rfl)).1
      · exact hz23 (Prod.mk.inj (B0.unique_in _ e21 _ e31 rfl)).1
      · have o1 := B0.acyclic _ e21; have o2 := B0.acyclic _ e32; have o3 := B0.acyclic _ e13
        dsimp only at o1 o2 o3; omega
    obtain ⟨u, v, huS, hvS, huv, hadj_uv, huv_notB0⟩ := hex_uv
    have hu_adj : G.Adj x0'.val u.val := by
      simp only [mem_insert, mem_singleton] at huS
      rcases huS with rfl | rfl | rfl <;> assumption
    have hv_adj : G.Adj x0'.val v.val := by
      simp only [mem_insert, mem_singleton] at hvS
      rcases hvS with rfl | rfl | rfl <;> assumption
    have huB1 : (x0', u) ∈ B1.arcs := hex u hu_adj
    have hvB1 : (x0', v) ∈ B1.arcs := hex v hv_adj
    have hux0 : u ≠ x0' := fun h => hT.1 x0'.val (h ▸ hu_adj)
    have hvx0 : v ≠ x0' := fun h => hT.1 x0'.val (h ▸ hv_adj)
    let arcs' : Finset (↥Y × ↥Y) := insert (u, v) (B1.arcs.erase (x0', v))
    let ord' : ↥Y → ℕ := fun w => if w = x0' then 0 else if w = u then 1 else B1.ord w + 2
    have hx0u_in : (x0', u) ∈ arcs' :=
      mem_insert_of_mem (mem_erase.mpr ⟨fun h => huv (Prod.mk.inj h).2, huB1⟩)
    have huv_in : (u, v) ∈ arcs' := mem_insert_self _ _
    let hB1'_struct : OutForest (indArcs G Y) {x0'} := {
      arcs := arcs'
      sub := insert_subset (mem_indArcs.mpr hadj_uv) ((erase_subset _ _).trans B1.sub)
      ord := ord'
      acyclic := by
        intro q hq
        rcases mem_insert.mp hq with rfl | hqe
        · simp [ord', hux0, hvx0, huv.symm]
        · have hqB1 := (mem_erase.mp hqe).2
          have hq2ne0 : q.2 ≠ x0' := fun h => B1.dst_not_root q hqB1 (mem_singleton.mpr h)
          by_cases hq2u : q.2 = u
          · have hqeq : q = (x0', u) := B1.unique_in q hqB1 (x0', u) huB1 hq2u
            subst hqeq
            simp [ord', hux0]
          · have hq2_val : ord' q.2 = B1.ord q.2 + 2 := by simp [ord', hq2ne0, hq2u]
            rw [hq2_val]
            by_cases hq10 : q.1 = x0'
            · simp [ord', hq10]
            · by_cases hq1u : q.1 = u
              · rw [hq1u]; simp [ord', hux0]
              · have := B1.acyclic q hqB1
                simp [ord', hq10, hq1u]
                omega
      dst_not_root := by
        intro q hq
        rcases mem_insert.mp hq with rfl | hqe
        · exact fun hm => hvx0 (mem_singleton.mp hm)
        · exact B1.dst_not_root q (mem_erase.mp hqe).2
      unique_in := by
        intro q1 hq1 q2 hq2 heq
        rcases mem_insert.mp hq1 with rfl | h1 <;> rcases mem_insert.mp hq2 with rfl | h2
        · rfl
        · have hq2_eq : q2 = (x0', v) := B1.unique_in q2 (mem_erase.mp h2).2 (x0', v) hvB1 heq.symm
          exact ((mem_erase.mp h2).1 hq2_eq).elim
        · have hq1_eq : q1 = (x0', v) := B1.unique_in q1 (mem_erase.mp h1).2 (x0', v) hvB1 heq
          exact ((mem_erase.mp h1).1 hq1_eq).elim
        · exact B1.unique_in q1 (mem_erase.mp h1).2 q2 (mem_erase.mp h2).2 heq
      reach := by
        intro w
        obtain ⟨r, hr, hrw⟩ := B1.reach w
        have hre : r = x0' := mem_singleton.mp hr
        rw [hre] at hrw
        refine ⟨x0', mem_singleton_self x0', ?_⟩
        induction hrw with
        | refl => exact .refl
        | @tail b c _ hbc ih =>
          by_cases hstep : (b, c) = (x0', v)
          · have hb : b = x0' := (Prod.mk.inj hstep).1
            have hc : c = v := (Prod.mk.inj hstep).2
            subst hb; subst hc
            exact (ih.tail hx0u_in).tail huv_in
          · exact ih.tail (mem_insert_of_mem (mem_erase.mpr ⟨hstep, hbc⟩))
    }
    refine ⟨hB1'_struct, ?_, v, hv_adj, ?_⟩
    · rw [Finset.disjoint_right]
      intro p hp
      change p ∈ arcs' at hp
      rcases mem_insert.mp hp with rfl | hpe
      · exact huv_notB0
      · exact Finset.disjoint_right.mp hdisj (mem_erase.mp hpe).2
    · intro hm
      change (x0', v) ∈ arcs' at hm
      rcases mem_insert.mp hm with heq | hpe
      · exact hux0 (Prod.mk.inj heq).1.symm
      · exact (mem_erase.mp hpe).1 rfl

/-- Case 4b: pair `{a0, a1}` with `a0 → a1`, `outDeg a0 = 2`, `outDeg a1 = 2`, out-arcs into
`Y = {a0, a1}ᶜ` (`|Y| ≥ 4`) `a0 → x0, a1 → x1, a1 → x2` with `x0 ≠ x1`, `x1 ≠ x2`, and
`3 ≤ outDeg x0`, `3 ≤ outDeg x1`. Handles both `|A| = 2` and transitive `|A| = 3`! -/
private lemma case4_pair {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) (h2 : IsKArcStrong G 2) (hno : NoNontrivTwoCut G)
    (a0 a1 x0 x1 x2 : V)
    (ha01 : G.Adj a0 a1) (hx0 : G.Adj a0 x0) (hx1 : G.Adj a1 x1) (hx2 : G.Adj a1 x2)
    (hx0Y : x0 ∉ ({a0, a1} : Finset V))
    (hx1Y : x1 ∉ ({a0, a1} : Finset V))
    (hx2Y : x2 ∉ ({a0, a1} : Finset V))
    (hx01 : x0 ≠ x1) (hx12 : x1 ≠ x2)
    (hd0 : outDeg G a0 = 2) (hd1 : outDeg G a1 = 2)
    (hdx0 : 3 ≤ outDeg G x0) (hdx1 : 3 ≤ outDeg G x1)
    (hY4 : 4 ≤ ({a0, a1}ᶜ : Finset V).card) : HasSAD G := by
  classical
  let A : Finset V := {a0, a1}
  let Y : Finset V := Aᶜ
  have hYcard : 4 ≤ Y.card := hY4
  have hne01 : a0 ≠ a1 := fun h => hT.1 a0 (h ▸ ha01)
  have hAcard : A.card = 2 := Finset.card_pair hne01
  have hx0m : x0 ∈ Y := Finset.mem_compl.mpr hx0Y
  have hx1m : x1 ∈ Y := Finset.mem_compl.mpr hx1Y
  have hx2m : x2 ∈ Y := Finset.mem_compl.mpr hx2Y
  -- Exact out-neighbor sets of a0 and a1
  have hout_a0 : ∀ w : V, G.Adj a0 w → w = a1 ∨ w = x0 := by
    have hx0a1 : x0 ≠ a1 := fun h => hx0Y (by simp [h])
    have hsub : ({a1, x0} : Finset V) ⊆ univ.filter (fun w => G.Adj a0 w) := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
    have hcard : ({a1, x0} : Finset V).card = (univ.filter (fun w => G.Adj a0 w)).card := by
      rw [Finset.card_pair hx0a1.symm]; exact hd0.symm
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro w hw
    have : w ∈ ({a1, x0} : Finset V) := heq ▸ mem_filter.mpr ⟨mem_univ _, hw⟩
    simpa using this
  have hout_a1 : ∀ w : V, G.Adj a1 w → w = x1 ∨ w = x2 := by
    have hsub : ({x1, x2} : Finset V) ⊆ univ.filter (fun w => G.Adj a1 w) := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
    have hcard : ({x1, x2} : Finset V).card = (univ.filter (fun w => G.Adj a1 w)).card := by
      rw [Finset.card_pair hx12]; exact hd1.symm
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    intro w hw
    have : w ∈ ({x1, x2} : Finset V) := heq ▸ mem_filter.mpr ⟨mem_univ _, hw⟩
    simpa using this
  have hy_a0 : ∀ y ∈ Y, y ≠ x0 → G.Adj y a0 := fun y hy hne => by
    have hya : y ≠ a0 := fun h => (Finset.mem_compl.mp hy) (by simp [A, h])
    refine (hT.2 y a0 hya).mpr fun ha => ?_
    rcases hout_a0 y ha with rfl | rfl
    · exact (Finset.mem_compl.mp hy) (by simp [A])
    · exact hne rfl
  have hy_a1 : ∀ y ∈ Y, y ≠ x1 → y ≠ x2 → G.Adj y a1 := fun y hy h1 h2' => by
    have hya : y ≠ a1 := fun h => (Finset.mem_compl.mp hy) (by simp [A, h])
    refine (hT.2 y a1 hya).mpr fun ha => ?_
    rcases hout_a1 y ha with rfl | rfl
    · exact h1 rfl
    · exact h2' rfl
  -- Generalized Lovasz on G[Y] with R1 = {x0, x1}, R2 = {x2}
  let x0' : ↥Y := ⟨x0, hx0m⟩
  let x1' : ↥Y := ⟨x1, hx1m⟩
  let x2' : ↥Y := ⟨x2, hx2m⟩
  obtain ⟨B0, B1_raw, hB_disj_raw⟩ := lovasz_two_forests (indArcs G Y) {x0', x1'} {x2'}
      (insert_nonempty x0' {x1'}) (by
    intro W hWne
    rw [card_arcInCut_indArcs]
    let WV := W.image Subtype.val
    have hWVne : WV.Nonempty := hWne.image _
    have hWVsub : WV ⊆ Y := fun w hw => by obtain ⟨q, _, rfl⟩ := mem_image.mp hw; exact q.property
    have hWVc : A ⊆ WVᶜ := fun a ha => Finset.mem_compl.mpr fun hw => (Finset.mem_compl.mp (hWVsub hw)) ha
    have hWVc2 : 2 ≤ WVᶜ.card := hAcard ▸ Finset.card_le_card hWVc
    have hWVnu : WV ≠ univ := fun h => by
      have : WVᶜ = ∅ := by rw [h, compl_univ]
      rw [this] at hWVc2; simp at hWVc2
    have hsub : inCut G WV ⊆
        ((Y \ WV) ×ˢ WV).filter (fun p => G.Adj p.1 p.2) ∪
        ((if x0 ∈ WV then {(a0, x0)} else ∅) ∪
          ((if x1 ∈ WV then {(a1, x1)} else ∅) ∪ (if x2 ∈ WV then {(a1, x2)} else ∅))) := by
      intro p hp
      rw [mem_inCut] at hp
      by_cases hp1Y : p.1 ∈ Y
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hp1Y, hp.1⟩, hp.2.1⟩, hp.2.2⟩)
      · have hp1A : p.1 ∈ A := by simpa [Y] using hp1Y
        refine mem_union_right _ ?_
        simp only [A, mem_insert, mem_singleton] at hp1A
        rcases hp1A with h1 | h1
        · rcases hout_a0 p.2 (h1 ▸ hp.2.2) with h2' | h2'
          · exact ((Finset.mem_compl.mp (hWVsub hp.2.1)) (by simp [A, h2'])).elim
          · refine mem_union_left _ ?_
            have hx0W : x0 ∈ WV := h2' ▸ hp.2.1
            have hpEq : p = (a0, x0) := Prod.ext h1 h2'
            simp [hx0W, hpEq]
        · rcases hout_a1 p.2 (h1 ▸ hp.2.2) with h2' | h2'
          · refine mem_union_right _ (mem_union_left _ ?_)
            have hx1W : x1 ∈ WV := h2' ▸ hp.2.1
            have hpEq : p = (a1, x1) := Prod.ext h1 h2'
            simp [hx1W, hpEq]
          · refine mem_union_right _ (mem_union_right _ ?_)
            have hx2W : x2 ∈ WV := h2' ▸ hp.2.1
            have hpEq : p = (a1, x2) := Prod.ext h1 h2'
            simp [hx2W, hpEq]
    have h01iff : Disjoint W {x0', x1'} ↔ x0 ∉ WV ∧ x1 ∉ WV := by
      simp only [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
      constructor
      · rintro ⟨h1, h2'⟩
        exact ⟨fun hm => by obtain ⟨q, hqW, hqv⟩ := mem_image.mp hm; exact h1 ((Subtype.ext hqv : q = x0') ▸ hqW),
               fun hm => by obtain ⟨q, hqW, hqv⟩ := mem_image.mp hm; exact h2' ((Subtype.ext hqv : q = x1') ▸ hqW)⟩
      · rintro ⟨h1, h2'⟩
        exact ⟨fun hm => h1 (mem_image.mpr ⟨x0', hm, rfl⟩),
               fun hm => h2' (mem_image.mpr ⟨x1', hm, rfl⟩)⟩
    have h2iff : Disjoint W {x2'} ↔ x2 ∉ WV := by
      rw [Finset.disjoint_singleton_right]
      constructor
      · intro h hm; obtain ⟨q, hqW, hqv⟩ := mem_image.mp hm; exact h ((Subtype.ext hqv : q = x2') ▸ hqW)
      · intro h hm; exact h (mem_image.mpr ⟨x2', hm, rfl⟩)
    have hU := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hU2 := Finset.card_union_le
      (if x0 ∈ WV then ({(a0, x0)} : Finset (V × V)) else ∅)
      ((if x1 ∈ WV then {(a1, x1)} else ∅) ∪ (if x2 ∈ WV then {(a1, x2)} else ∅))
    have hU3 := Finset.card_union_le
      (if x1 ∈ WV then ({(a1, x1)} : Finset (V × V)) else ∅)
      (if x2 ∈ WV then {(a1, x2)} else ∅)
    have hcut_bd : (inCut G WV).card ≤
        (((Y \ WV) ×ˢ WV).filter (fun p => G.Adj p.1 p.2)).card +
        (if x0 ∈ WV then 1 else 0) + (if x1 ∈ WV then 1 else 0) + (if x2 ∈ WV then 1 else 0) := by
      by_cases c0 : x0 ∈ WV <;> by_cases c1 : x1 ∈ WV <;> by_cases c2 : x2 ∈ WV <;>
        simp only [c0, c1, c2, ↓reduceIte, card_singleton, card_empty, empty_union, union_empty] at hU hU2 hU3 ⊢ <;> omega
    change 2 ≤ (((Y \ WV) ×ˢ WV).filter (fun p => G.Adj p.1 p.2)).card +
      (if Disjoint W {x0', x1'} then 0 else 1) + (if Disjoint W {x2'} then 0 else 1)
    by_cases hW2 : 2 ≤ WV.card
    · have h3 := noNontrivTwoCut_inCut hno WV hW2 hWVc2
      simp only [h01iff, h2iff]
      have := lovasz_arith_three (((Y \ WV) ×ˢ WV).filter (fun p => G.Adj p.1 p.2)).card
        (inCut G WV).card (x2 ∈ WV) (x0 ∈ WV) (x1 ∈ WV) (by omega) (Or.inl h3)
      omega
    · have hW1 : WV.card = 1 := by have := Finset.card_pos.mpr hWVne; omega
      have h2' := isKArcStrong_two_inCut h2 WV hWVne hWVnu
      have hnotboth : ¬ (x0 ∈ WV ∧ x1 ∈ WV) := by
        rintro ⟨h1, h2''⟩
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hW1
        rw [hz, mem_singleton] at h1 h2''
        exact hx01 (h1.trans h2''.symm)
      simp only [h01iff, h2iff]
      have := lovasz_arith_three (((Y \ WV) ×ˢ WV).filter (fun p => G.Adj p.1 p.2)).card
        (inCut G WV).card (x2 ∈ WV) (x0 ∈ WV) (x1 ∈ WV) (by omega) (Or.inr ⟨h2', hnotboth⟩)
      omega)
  -- If x0 = x2, apply 3-out-neighbor swap at x0' = x2' so x0' has an out-arc outside B1!
  obtain ⟨B1, hB_disj, hx0eq_swap⟩ :
      ∃ B1 : OutForest (indArcs G Y) {x2'}, Disjoint B0.arcs B1.arcs ∧
        (x0 = x2 → ∃ z : ↥Y, G.Adj x0'.val z.val ∧ (x0', z) ∉ B1.arcs) := by
    by_cases h02 : x0 = x2
    · have h3out : 3 ≤ (univ.filter (fun z : ↥Y => G.Adj x0'.val z.val)).card := by
        have hbij : (univ.filter (fun z : ↥Y => G.Adj x0'.val z.val)).card = outDeg G x0 := by
          unfold outDeg
          refine Finset.card_bij (fun z _ => z.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro z hz; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
          · intro w hw
            have hadj := (mem_filter.mp hw).2
            have hwY : w ∈ Y := by
              rw [Finset.mem_compl]
              intro hwA
              simp only [A, mem_insert, mem_singleton] at hwA
              rcases hwA with hw0 | hw1
              · rw [hw0] at hadj
                exact (hT.2 a0 x0 (fun h => hx0Y (by simp [h]))).mp hx0 hadj
              · rw [hw1] at hadj
                exact (hT.2 a1 x0 (fun h => hx0Y (by simp [h]))).mp (h02 ▸ hx2) hadj
            exact ⟨⟨w, hwY⟩, mem_filter.mpr ⟨mem_univ _, hadj⟩, rfl⟩
        omega
      have hx02' : x0' = x2' := Subtype.ext h02
      let B1_in : OutForest (indArcs G Y) {x0'} :=
        ⟨B1_raw.arcs, B1_raw.sub, B1_raw.ord, B1_raw.acyclic,
         fun p hp => by rw [hx02']; exact B1_raw.dst_not_root p hp,
         B1_raw.unique_in,
         fun v => by obtain ⟨r, hr, hrv⟩ := B1_raw.reach v; exact ⟨r, by rw [hx02']; exact hr, hrv⟩⟩
      obtain ⟨B1', hdisj', z, hz1, hz2⟩ :=
        swap_root_outarc hT Y x0' x1' B0 B1_in hB_disj_raw h3out
      let B1_out : OutForest (indArcs G Y) {x2'} :=
        ⟨B1'.arcs, B1'.sub, B1'.ord, B1'.acyclic,
         fun p hp => by rw [← hx02']; exact B1'.dst_not_root p hp,
         B1'.unique_in,
         fun v => by obtain ⟨r, hr, hrv⟩ := B1'.reach v; exact ⟨r, by rw [← hx02']; exact hr, hrv⟩⟩
      exact ⟨B1_out, hdisj', fun _ => ⟨z, hz1, hz2⟩⟩
    · exact ⟨B1_raw, hB_disj_raw, fun h => (h02 h).elim⟩
  -- Define leaf predicate of B1
  let isLeaf (y : ↥Y) : Prop := ∀ z : ↥Y, (y, z) ∉ B1.arcs
  -- Note x2' is NOT a leaf of B1 (since |Y| >= 4 > 1)!
  have hx2_notLeaf : ¬ isLeaf x2' := by
    intro hL
    have hYne : (Y.erase x2).Nonempty := by
      rw [← Finset.card_pos, card_erase_of_mem hx2m]; omega
    obtain ⟨w, hwm⟩ := hYne
    have hwY : w ∈ Y := (mem_erase.mp hwm).2
    have hwne : w ≠ x2 := (mem_erase.mp hwm).1
    obtain ⟨r, hr, hrw⟩ := B1.reach ⟨w, hwY⟩
    have hre : r = x2' := mem_singleton.mp hr
    subst hre
    have hfirst : ∀ {u v : ↥Y}, Relation.ReflTransGen (ofArcs B1.arcs).Adj u v →
        u ≠ v → ∃ z : ↥Y, (u, z) ∈ B1.arcs := by
      intro u v h
      induction h with
      | refl => intro hne; exact (hne rfl).elim
      | @tail p q hpq hstep ih =>
        intro huq
        by_cases hup : u = p
        · subst hup; exact ⟨q, hstep⟩
        · exact ih hup
    obtain ⟨z, hz⟩ := hfirst hrw (fun heq => hwne (congrArg Subtype.val heq).symm)
    exact hL z hz
  -- Pick a witness y* ∈ Y \ {x0, x1, x2} (exists since |Y| >= 4)!
  have hYother : (Y \ {x0, x1, x2}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hc := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he)).trans
      (Finset.card_le_three)
    omega
  obtain ⟨ystar, hystarm⟩ := hYother
  have hystarY : ystar ∈ Y := (mem_sdiff.mp hystarm).1
  have hystar0 : ystar ≠ x0 := fun h => (mem_sdiff.mp hystarm).2 (by simp [h])
  have hystar1 : ystar ≠ x1 := fun h => (mem_sdiff.mp hystarm).2 (by simp [h])
  have hystar2 : ystar ≠ x2 := fun h => (mem_sdiff.mp hystarm).2 (by simp [h])
  -- Define C2 (Color 1): B1 + {(a0, a1), (a1, x2)} + return arcs from leaves of B1 (plus ystar -> a0 if needed)!
  let leafArcs : Finset (V × V) :=
    ((univ : Finset ↥Y).filter isLeaf).image fun y =>
      if y.val = x0 then (y.val, a1) else (y.val, a0)
  let hasLeafToA0 : Prop := ∃ y : ↥Y, isLeaf y ∧ y.val ≠ x0
  let extraA0 : Finset (V × V) := if hasLeafToA0 then ∅ else {(ystar, a0)}
  let C2 : Finset (V × V) := liftArcs B1.arcs ∪ {(a0, a1), (a1, x2)} ∪ leafArcs ∪ extraA0
  -- Verify every arc of C2 is an arc of G!
  have hleaf_adj : ∀ p ∈ leafArcs, G.Adj p.1 p.2 ∧ p.1 ∈ Y ∧ p.2 ∈ A := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    have hyL : isLeaf y := (mem_filter.mp hy).2
    have hyne2 : y.val ≠ x2 := fun h => hx2_notLeaf ((Subtype.ext h : y = x2') ▸ hyL)
    by_cases hy0 : y.val = x0
    · simp only [if_pos hy0]
      exact ⟨hy_a1 y.val y.property (hy0 ▸ hx01) hyne2, y.property, by simp [A]⟩
    · simp only [if_neg hy0]
      exact ⟨hy_a0 y.val y.property hy0, y.property, by simp [A]⟩
  have hC2_adj : ∀ p ∈ C2, G.Adj p.1 p.2 := by
    intro p hp
    simp only [C2, mem_union, mem_insert, mem_singleton] at hp
    rcases hp with ((h | rfl | rfl) | h) | h
    · exact (liftArcs_adj B1.sub p h).1
    · exact ha01
    · exact hx2
    · exact (hleaf_adj p h).1
    · dsimp [extraA0] at h
      split_ifs at h
      · simp at h
      · rw [mem_singleton.mp h]; exact hy_a0 ystar hystarY hystar0
  -- Verify C2 is strong (via hub x2)!
  have hC2_strong : IsStrong (ofArcs C2) := by
    have hB1sub : liftArcs B1.arcs ⊆ C2 :=
      (subset_union_left.trans subset_union_left).trans subset_union_left
    have ea01 : (ofArcs C2).Adj a0 a1 := by simp [ofArcs, C2]
    have ea1x2 : (ofArcs C2).Adj a1 x2 := by simp [ofArcs, C2]
    have hx2_Y : ∀ y ∈ Y, Relation.ReflTransGen (ofArcs C2).Adj x2 y := fun y hy => by
      obtain ⟨r, hr, hrw⟩ := B1.reach ⟨y, hy⟩
      have hre : r = x2' := mem_singleton.mp hr
      subst hre
      exact liftArcs_reach hB1sub hrw
    have hex_to_a0 : ∃ w ∈ Y, (ofArcs C2).Adj w a0 := by
      by_cases hL : hasLeafToA0
      · obtain ⟨y, hyL, hy0⟩ := hL
        refine ⟨y.val, y.property, ?_⟩
        have hmem : (y.val, a0) ∈ leafArcs := by
          refine mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hyL⟩, ?_⟩
          simp [hy0]
        exact subset_union_left (subset_union_right hmem)
      · refine ⟨ystar, hystarY, ?_⟩
        exact subset_union_right (by simp [extraA0, hL])
    obtain ⟨wa0, hwa0Y, hwa0_adj⟩ := hex_to_a0
    have hx2_a0 : Relation.ReflTransGen (ofArcs C2).Adj x2 a0 :=
      (hx2_Y wa0 hwa0Y).tail hwa0_adj
    refine isStrong_of_hub x2 (fun w => ?_) (fun w => ?_)
    · by_cases hw : w ∈ Y
      · exact hx2_Y w hw
      · have hwA : w ∈ A := by simpa [Y] using hw
        simp only [A, mem_insert, mem_singleton] at hwA
        rcases hwA with rfl | rfl
        · exact hx2_a0
        · exact hx2_a0.tail ea01
    · by_cases hw : w ∈ Y
      · obtain ⟨l, hwl, hlLeaf⟩ := outForest_reaches_leaf B1 ⟨w, hw⟩
        have hwl' := liftArcs_reach hB1sub hwl
        have hl_mem : (if l.val = x0 then (l.val, a1) else (l.val, a0)) ∈ C2 :=
          subset_union_left (subset_union_right (mem_image.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, hlLeaf⟩, rfl⟩))
        by_cases hl0 : l.val = x0
        · simp only [if_pos hl0] at hl_mem
          exact (hwl'.tail hl_mem).tail ea1x2
        · simp only [if_neg hl0] at hl_mem
          exact ((hwl'.tail hl_mem).tail ea01).tail ea1x2
      · have hwA : w ∈ A := by simpa [Y] using hw
        simp only [A, mem_insert, mem_singleton] at hwA
        rcases hwA with rfl | rfl
        · exact (Relation.ReflTransGen.single ea01).tail ea1x2
        · exact .single ea1x2
  -- Define C1 := all arcs of G outside C2!
  let allG : Finset (V × V) := (univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)
  let C1 : Finset (V × V) := allG \ C2
  -- Quick membership facts in C1:
  have hB0_in_C1 : liftArcs B0.arcs ⊆ C1 := by
    intro p hp
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (liftArcs_adj B0.sub p hp).1⟩, ?_⟩
    have hpY := (liftArcs_adj B0.sub p hp).2
    simp only [C2, mem_union, mem_insert, mem_singleton, not_or]
    refine ⟨⟨⟨?_, ⟨fun h => (Finset.mem_compl.mp hpY.1) (by simp [A, (Prod.mk.inj h).1]),
                    fun h => (Finset.mem_compl.mp hpY.1) (by simp [A, (Prod.mk.inj h).1])⟩⟩, ?_⟩, ?_⟩
    · exact Finset.disjoint_left.mp (liftArcs_disjoint hB_disj) hp
    · intro hL; exact (Finset.mem_compl.mp hpY.2) (hleaf_adj p hL).2.2
    · intro hE; dsimp [extraA0] at hE; split_ifs at hE
      · simp at hE
      · rw [mem_singleton.mp hE] at hpY; exact (Finset.mem_compl.mp hpY.2) (by simp [A])
  have ha0x0_in_C1 : (a0, x0) ∈ C1 := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx0⟩, ?_⟩
    simp only [C2, mem_union, mem_insert, mem_singleton, not_or]
    refine ⟨⟨⟨fun h => (Finset.mem_compl.mp (liftArcs_adj B1.sub _ h).2.1) (by simp [A]),
        ⟨fun h => hx0Y (by simp [(Prod.mk.inj h).2]), fun h => hne01 (Prod.mk.inj h).1⟩⟩,
        fun h => (Finset.mem_compl.mp (hleaf_adj _ h).2.1) (by simp [A])⟩, ?_⟩
    dsimp [extraA0]; split_ifs
    · simp
    · rw [mem_singleton]; intro h; exact hx0Y (by simp [(Prod.mk.inj h).2])
  have ha1x1_in_C1 : (a1, x1) ∈ C1 := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx1⟩, ?_⟩
    simp only [C2, mem_union, mem_insert, mem_singleton, not_or]
    refine ⟨⟨⟨fun h => (Finset.mem_compl.mp (liftArcs_adj B1.sub _ h).2.1) (by simp [A]),
        ⟨fun h => hne01.symm (Prod.mk.inj h).1, fun h => hx12 (Prod.mk.inj h).2⟩⟩,
        fun h => (Finset.mem_compl.mp (hleaf_adj _ h).2.1) (by simp [A])⟩, ?_⟩
    dsimp [extraA0]; split_ifs
    · simp
    · rw [mem_singleton]; intro h; exact hx1Y (by simp [(Prod.mk.inj h).2])
  have hya1_not_C2 : ∀ y ∈ Y, y ≠ x0 → y ≠ x1 → y ≠ x2 → (y, a1) ∈ C1 := by
    intro y hy hy0 hy1 hy2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy_a1 y hy hy1 hy2⟩, ?_⟩
    simp only [C2, mem_union, mem_insert, mem_singleton, not_or]
    refine ⟨⟨⟨fun h => (Finset.mem_compl.mp (liftArcs_adj B1.sub _ h).2.2) (by simp [A]),
        ⟨fun h => (Finset.mem_compl.mp hy) (by simp [A, (Prod.mk.inj h).1]),
         fun h => (Finset.mem_compl.mp hy) (by simp [A, (Prod.mk.inj h).1])⟩⟩, ?_⟩, ?_⟩
    · intro hL
      obtain ⟨z, _, hzeq⟩ := mem_image.mp hL
      by_cases hz0 : z.val = x0
      · simp only [if_pos hz0] at hzeq; exact hy0 ((Prod.mk.inj hzeq).1.symm.trans hz0)
      · simp only [if_neg hz0] at hzeq; exact hne01 (Prod.mk.inj hzeq).2
    · intro hE; dsimp [extraA0] at hE; split_ifs at hE
      · simp at hE
      · exact hne01.symm (Prod.mk.inj (mem_singleton.mp hE)).2
  have hmem_C2_a1 : ∀ y : ↥Y, (y.val, a1) ∈ C2 → y.val = x0 ∧ isLeaf y := by
    intro y hyC2
    simp only [C2, mem_union, mem_insert, mem_singleton] at hyC2
    rcases hyC2 with ((h | h | h) | h) | h
    · exact ((Finset.mem_compl.mp (liftArcs_adj B1.sub _ h).2.2) (by simp [A])).elim
    · exact ((Finset.mem_compl.mp y.property) (by simp [A, (Prod.mk.inj h).1])).elim
    · exact ((Finset.mem_compl.mp y.property) (by simp [A, (Prod.mk.inj h).1])).elim
    · obtain ⟨z, hz, hzeq⟩ := mem_image.mp h
      by_cases hz0 : z.val = x0
      · simp only [if_pos hz0] at hzeq
        have hyz : y = z := Subtype.ext (Prod.mk.inj hzeq).1.symm
        exact ⟨hyz ▸ hz0, hyz ▸ (mem_filter.mp hz).2⟩
      · simp only [if_neg hz0] at hzeq
        exact (hne01 (Prod.mk.inj hzeq).2).elim
    · dsimp [extraA0] at h; split_ifs at h
      · simp at h
      · exact (hne01.symm (Prod.mk.inj (mem_singleton.mp h)).2).elim
  have hmem_C2_a0 : ∀ y : ↥Y, (y.val, a0) ∈ C2 →
      (isLeaf y ∧ y.val ≠ x0) ∨ (¬ hasLeafToA0 ∧ y.val = ystar) := by
    intro y hyC2
    simp only [C2, mem_union, mem_insert, mem_singleton] at hyC2
    rcases hyC2 with ((h | h | h) | h) | h
    · exact ((Finset.mem_compl.mp (liftArcs_adj B1.sub _ h).2.2) (by simp [A])).elim
    · exact ((Finset.mem_compl.mp y.property) (by simp [A, (Prod.mk.inj h).1])).elim
    · exact ((Finset.mem_compl.mp y.property) (by simp [A, (Prod.mk.inj h).1])).elim
    · obtain ⟨z, hz, hzeq⟩ := mem_image.mp h
      by_cases hz0 : z.val = x0
      · simp only [if_pos hz0] at hzeq; exact (hne01.symm (Prod.mk.inj hzeq).2).elim
      · simp only [if_neg hz0] at hzeq
        have hyz : y = z := Subtype.ext (Prod.mk.inj hzeq).1.symm
        exact Or.inl ⟨hyz ▸ (mem_filter.mp hz).2, hyz ▸ hz0⟩
    · dsimp [extraA0] at h; split_ifs at h with hL
      · simp at h
      · exact Or.inr ⟨hL, (Prod.mk.inj (mem_singleton.mp h)).1⟩
  have hmem_C2_Y : ∀ u v : ↥Y, (u.val, v.val) ∈ C2 → (u, v) ∈ B1.arcs := by
    intro u v huvC2
    simp only [C2, mem_union, mem_insert, mem_singleton] at huvC2
    rcases huvC2 with ((h | h | h) | h) | h
    · obtain ⟨q, hq, hqeq⟩ := mem_image.mp h
      have h1 : q.1 = u := Subtype.ext (Prod.mk.inj hqeq).1
      have h2' : q.2 = v := Subtype.ext (Prod.mk.inj hqeq).2
      exact (Prod.ext h1 h2' : q = (u, v)) ▸ hq
    · exact ((Finset.mem_compl.mp u.property) (by simp [A, (Prod.mk.inj h).1])).elim
    · exact ((Finset.mem_compl.mp u.property) (by simp [A, (Prod.mk.inj h).1])).elim
    · exact ((Finset.mem_compl.mp v.property) (hleaf_adj _ h).2.2).elim
    · dsimp [extraA0] at h; split_ifs at h
      · simp at h
      · exact ((Finset.mem_compl.mp v.property) (by simp [A, (Prod.mk.inj (mem_singleton.mp h)).2])).elim
  -- Helper: if S has no outgoing arcs in C1, every B0-arc leaving S_Y is impossible!
  have hB0_closed : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∉ S, (u, v) ∉ C1) →
      x0 ∈ S → x1 ∈ S → Y ⊆ S := by
    intro S hnoC1 hx0S hx1S y hyY
    obtain ⟨r, hr, hry⟩ := B0.reach ⟨y, hyY⟩
    have hrS : r.val ∈ S := by
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    have hstep : ∀ {a b : ↥Y}, Relation.ReflTransGen (ofArcs B0.arcs).Adj a b →
        a.val ∈ S → b.val ∈ S := by
      intro a b h
      induction h with
      | refl => exact id
      | @tail p q _ hpq ih =>
        intro haS
        have hpS := ih haS
        by_contra hqS
        exact hnoC1 p.val hpS q.val hqS (hB0_in_C1 (mem_image.mpr ⟨(p, q), hpq, rfl⟩))
    exact hstep hry hrS
  -- Helper: non-leaf of B1 in Y \ {x0} exists (for both x0 ≠ x2 and x0 = x2!)
  have hex_nonleaf_ne_x0 : ∃ u : ↥Y, u.val ≠ x0 ∧ ¬ isLeaf u := by
    by_cases h02 : x0 = x2
    · obtain ⟨z, hz_adj, hz_notB1⟩ := hx0eq_swap h02
      have hzne : z ≠ x2' := fun h => hT.1 x0 (by
        have hv : z.val = x0 := (congrArg Subtype.val h).trans h02.symm
        rw [hv] at hz_adj; exact hz_adj)
      obtain ⟨r, hr, hrz⟩ := B1.reach z
      have hre : r = x2' := mem_singleton.mp hr
      subst hre
      cases hrz with
      | refl => exact (hzne rfl).elim
      | @tail u _ _ huz =>
        have hu0 : u.val ≠ x0 := by
          intro hu
          have hux2 : u = x0' := Subtype.ext hu
          exact hz_notB1 (hux2 ▸ huz)
        exact ⟨u, hu0, fun hL => hL z huz⟩
    · exact ⟨x2', Ne.symm h02, hx2_notLeaf⟩
  -- Helper: out-neighbors of y in Y when d^+_G(y) >= 3 and y has at most 1 out-arc to A
  have houtY_ge_two : ∀ y ∈ Y, 3 ≤ outDeg G y → ¬ (G.Adj y a0 ∧ G.Adj y a1) →
      2 ≤ (Y.filter (fun z => G.Adj y z)).card := by
    intro y hy hdeg hnotboth
    have hpart : (univ.filter (fun z => G.Adj y z)).card ≤
        (Y.filter (fun z => G.Adj y z)).card + (A.filter (fun z => G.Adj y z)).card := by
      have hsub : univ.filter (fun z => G.Adj y z) ⊆
          Y.filter (fun z => G.Adj y z) ∪ A.filter (fun z => G.Adj y z) := by
        intro z hz
        have hadj := (mem_filter.mp hz).2
        by_cases hzY : z ∈ Y
        · exact mem_union_left _ (mem_filter.mpr ⟨hzY, hadj⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨by simpa [Y] using hzY, hadj⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hAle1 : (A.filter (fun z => G.Adj y z)).card ≤ 1 := by
      by_contra hgt
      have h2A : 2 ≤ (A.filter (fun z => G.Adj y z)).card := by omega
      have hsub := filter_subset (fun z => G.Adj y z) A
      have heq : A.filter (fun z => G.Adj y z) = A := Finset.eq_of_subset_of_card_le hsub (by omega)
      have h0 : G.Adj y a0 := (mem_filter.mp (heq ▸ (by simp [A] : a0 ∈ A))).2
      have h1 : G.Adj y a1 := (mem_filter.mp (heq ▸ (by simp [A] : a1 ∈ A))).2
      exact hnotboth ⟨h0, h1⟩
    unfold outDeg at hdeg
    omega
  -- Prove C1 is strong by checking all cuts S!
  have hC1_strong : IsStrong (ofArcs C1) := by
    rw [isStrong_iff_outCut_nonempty]
    intro S hSne hSnu
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hnoC1 : ∀ u ∈ S, ∀ v ∉ S, (u, v) ∉ C1 := fun u hu v hv hmem => by
      have : (u, v) ∈ outCut (ofArcs C1) S := mem_outCut.mpr ⟨hu, hv, hmem⟩
      rw [hemp] at this; simp at this
    -- Split by membership of a0, a1 in S
    by_cases ha0S : a0 ∈ S <;> by_cases ha1S : a1 ∈ S
    · -- Case 2: a0 ∈ S and a1 ∈ S
      have hx0S : x0 ∈ S := by by_contra h; exact hnoC1 a0 ha0S x0 h ha0x0_in_C1
      have hx1S : x1 ∈ S := by by_contra h; exact hnoC1 a1 ha1S x1 h ha1x1_in_C1
      have hYS : Y ⊆ S := hB0_closed S hnoC1 hx0S hx1S
      apply hSnu
      ext w; simp only [mem_univ, iff_true]
      by_cases hw : w ∈ Y
      · exact hYS hw
      · have hwA : w ∈ A := by simpa [Y] using hw
        simp only [A, mem_insert, mem_singleton] at hwA
        rcases hwA with rfl | rfl <;> assumption
    · -- Case 3: a0 ∈ S and a1 ∉ S
      have hx0S : x0 ∈ S := by by_contra h; exact hnoC1 a0 ha0S x0 h ha0x0_in_C1
      -- Every y ∈ S ∩ Y must be in {x0, x1, x2} (else (y, a1) ∈ C1 leaves S!)
      have hSY_sub : ∀ y ∈ Y, y ∈ S → y = x0 ∨ y = x1 ∨ y = x2 := by
        intro y hy hyS
        by_contra hnot
        push Not at hnot
        exact hnoC1 y hyS a1 ha1S (hya1_not_C2 y hy hnot.1 hnot.2.1 hnot.2.2)
      -- Cannot have x1 ∈ S (else Y ⊆ S by B0, contradicting ystar ∉ S!)
      have hx1nS : x1 ∉ S := by
        intro hx1S
        have hYS := hB0_closed S hnoC1 hx0S hx1S
        rcases hSY_sub ystar hystarY (hYS hystarY) with h | h | h
        · exact hystar0 h
        · exact hystar1 h
        · exact hystar2 h
      -- So S ∩ Y ⊆ {x0, x2}
      by_cases h02 : x0 = x2
      · -- S ∩ Y = {x0}; use swap arc (x0', z) ∉ B1!
        obtain ⟨z, hz_adj, hz_notB1⟩ := hx0eq_swap h02
        have hzne0 : z.val ≠ x0 := fun h => hT.1 x0 (by rw [h] at hz_adj; exact hz_adj)
        have hznS : z.val ∉ S := by
          intro hzS
          rcases hSY_sub z.val z.property hzS with h | h | h
          · exact hzne0 h
          · exact hx1nS (h ▸ hzS)
          · exact hzne0 (h.trans h02.symm)
        have hC1mem : (x0, z.val) ∈ C1 :=
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hz_adj⟩, fun hc2 => hz_notB1 (hmem_C2_Y x0' z hc2)⟩
        exact hnoC1 x0 hx0S z.val hznS hC1mem
      · -- x0 ≠ x2: (x0, a1) ∈ G so (x0, a1) ∈ C2, hence x0' is a leaf of B1!
        have hx0_C2 : (x0, a1) ∈ C2 := by
          by_contra hn
          exact hnoC1 x0 hx0S a1 ha1S (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy_a1 x0 hx0m hx01 h02⟩, hn⟩)
        have hx0_leaf : isLeaf x0' := (hmem_C2_a1 x0' hx0_C2).2
        have hnotboth : ¬ (G.Adj x0 a0 ∧ G.Adj x0 a1) := fun h =>
          (hT.2 a0 x0 (fun he => hx0Y (by simp [he]))).mp hx0 h.1
        have h2out := houtY_ge_two x0 hx0m hdx0 hnotboth
        have hex_z : (Y.filter (fun z => G.Adj x0 z) \ {x2}).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro he
          have hc := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he)).trans (by simp : ({x2} : Finset V).card ≤ 1)
          omega
        obtain ⟨z, hzm⟩ := hex_z
        have hzY : z ∈ Y := (mem_filter.mp (mem_sdiff.mp hzm).1).1
        have hz_adj : G.Adj x0 z := (mem_filter.mp (mem_sdiff.mp hzm).1).2
        have hzne2 : z ≠ x2 := fun h => (mem_sdiff.mp hzm).2 (mem_singleton.mpr h)
        have hzne0 : z ≠ x0 := fun h => hT.1 x0 (h ▸ hz_adj)
        have hznS : z ∉ S := by
          intro hzS
          rcases hSY_sub z hzY hzS with h | h | h
          · exact hzne0 h
          · exact hx1nS (h ▸ hzS)
          · exact hzne2 h
        have hC1mem : (x0, z) ∈ C1 :=
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hz_adj⟩, fun hc2 => hx0_leaf ⟨z, hzY⟩ (hmem_C2_Y x0' ⟨z, hzY⟩ hc2)⟩
        exact hnoC1 x0 hx0S z hznS hC1mem
    · -- Case 4: a0 ∉ S and a1 ∈ S
      have hx1S : x1 ∈ S := by by_contra h; exact hnoC1 a1 ha1S x1 h ha1x1_in_C1
      by_cases hx0S : x0 ∈ S
      · -- Both x0, x1 ∈ S => Y ⊆ S => S = {a1} ∪ Y, V \ S = {a0}!
        have hYS := hB0_closed S hnoC1 hx0S hx1S
        obtain ⟨u, hu0, hu_notLeaf⟩ := hex_nonleaf_ne_x0
        have huS : u.val ∈ S := hYS u.property
        have hu_C2 : (u.val, a0) ∈ C2 := by
          by_contra hn
          exact hnoC1 u.val huS a0 ha0S (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy_a0 u.val u.property hu0⟩, hn⟩)
        rcases hmem_C2_a0 u hu_C2 with ⟨huL, _⟩ | ⟨hnoL, hustar⟩
        · exact hu_notLeaf huL
        · -- No leaf != x0 exists, yet x2' has a non-x0 leaf? Wait: pick any y ≠ x0, y ≠ ystar in Y!
          have hYrem : (Y \ {x0, ystar}).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro he
            have hc := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he)).trans Finset.card_le_two
            omega
          obtain ⟨w, hwm⟩ := hYrem
          have hwY : w ∈ Y := (mem_sdiff.mp hwm).1
          have hw0 : w ≠ x0 := fun h => (mem_sdiff.mp hwm).2 (by simp [h])
          have hwstar : w ≠ ystar := fun h => (mem_sdiff.mp hwm).2 (by simp [h])
          have hw_C2 : (w, a0) ∈ C2 := by
            by_contra hn
            exact hnoC1 w (hYS hwY) a0 ha0S (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy_a0 w hwY hw0⟩, hn⟩)
          rcases hmem_C2_a0 ⟨w, hwY⟩ hw_C2 with ⟨hwL, _⟩ | ⟨_, hEq⟩
          · exact hnoL ⟨⟨w, hwY⟩, hwL, hw0⟩
          · exact hwstar hEq
      · -- a0 ∉ S, a1 ∈ S, x0 ∉ S, x1 ∈ S!
        -- First show x1' is a leaf of B1 (otherwise (x1, a0) ∈ C1 leaves S!)
        have hx1_C2 : (x1, a0) ∈ C2 := by
          by_contra hn
          exact hnoC1 x1 hx1S a0 ha0S (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy_a0 x1 hx1m hx01.symm⟩, hn⟩)
        have hx1_leaf : isLeaf x1' := by
          rcases hmem_C2_a0 x1' hx1_C2 with ⟨hL, _⟩ | ⟨_, hEq⟩
          · exact hL
          · exact (hystar1 hEq.symm).elim
        have hhasL : hasLeafToA0 := ⟨x1', hx1_leaf, hx01.symm⟩
        -- Therefore EVERY y ∈ S ∩ Y is a leaf of B1!
        have hall_leaf : ∀ y : ↥Y, y.val ∈ S → isLeaf y := by
          intro y hyS
          have hy0 : y.val ≠ x0 := fun h => hx0S (h ▸ hyS)
          have hyC2 : (y.val, a0) ∈ C2 := by
            by_contra hn
            exact hnoC1 y.val hyS a0 ha0S (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy_a0 y.val y.property hy0⟩, hn⟩)
          rcases hmem_C2_a0 y hyC2 with ⟨hL, _⟩ | ⟨hnoL, _⟩
          · exact hL
          · exact (hnoL hhasL).elim
        -- Therefore NO arc of G goes from S ∩ Y to Y \ S!
        have hno_SY_TY : ∀ u ∈ Y, u ∈ S → ∀ v ∈ Y, v ∉ S → ¬ G.Adj u v := by
          intro u huY huS v hvY hvS hadj
          have huvC2 : (u, v) ∈ C2 := by
            by_contra hn
            exact hnoC1 u huS v hvS (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hadj⟩, hn⟩)
          exact hall_leaf ⟨u, huY⟩ huS ⟨v, hvY⟩ (hmem_C2_Y ⟨u, huY⟩ ⟨v, hvY⟩ huvC2)
        -- Look at cut Q = insert a0 S (so Q = A ∪ (S ∩ Y), Qᶜ = Y \ S)!
        let Q := insert a0 S
        have hx2nS : x2 ∉ S := fun hx2S => hx2_notLeaf (hall_leaf x2' hx2S)
        have hQcard : 2 ≤ Q.card := by
          have hsub : ({a0, a1} : Finset V) ⊆ Q := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact mem_insert_self _ _
            · exact mem_insert_of_mem ha1S
          exact hAcard ▸ Finset.card_le_card hsub
        -- Check whether |Qᶜ| >= 2!
        by_cases hQc2 : 2 ≤ Qᶜ.card
        · -- Every arc in outCut G Q must be (a0, x0) or (a1, x2), so |outCut G Q| <= 2, contradicting hno!
          have hsub_cut : outCut G Q ⊆ {(a0, x0), (a1, x2)} := by
            intro p hp
            rw [mem_outCut] at hp
            have hp2Y : p.2 ∈ Y := by
              rw [Finset.mem_compl]; intro hp2A
              simp only [A, mem_insert, mem_singleton] at hp2A
              rcases hp2A with h | h
              · exact hp.2.1 (h ▸ mem_insert_self a0 S)
              · exact hp.2.1 (h ▸ mem_insert_of_mem ha1S)
            have hp2nS : p.2 ∉ S := fun hm => hp.2.1 (mem_insert_of_mem hm)
            rcases mem_insert.mp hp.1 with hp1a0 | hp1S
            · rcases hout_a0 p.2 (hp1a0 ▸ hp.2.2) with h2' | h2'
              · exact (hp.2.1 (h2' ▸ mem_insert_of_mem ha1S)).elim
              · have hpEq : p = (a0, x0) := Prod.ext hp1a0 h2'
                simp [hpEq]
            · by_cases hp1a1 : p.1 = a1
              · rcases hout_a1 p.2 (hp1a1 ▸ hp.2.2) with h2' | h2'
                · exact (hp2nS (h2' ▸ hx1S)).elim
                · have hpEq : p = (a1, x2) := Prod.ext hp1a1 h2'
                  simp [hpEq]
              · have hp1Y : p.1 ∈ Y := by
                  rw [Finset.mem_compl]; intro hp1A
                  simp only [A, mem_insert, mem_singleton] at hp1A
                  rcases hp1A with h | h
                  · exact ha0S (h ▸ hp1S)
                  · exact hp1a1 h
                exact (hno_SY_TY p.1 hp1Y hp1S p.2 hp2Y hp2nS hp.2.2).elim
          have hle2 := (Finset.card_le_card hsub_cut).trans Finset.card_le_two
          have h3 := hno Q hQcard hQc2
          omega
        · -- |Qᶜ| <= 1, and x2 ∈ Qᶜ (since x2 ≠ a0 and x2 ∉ S) and x0 ∈ Qᶜ (since x0 ≠ a0 and x0 ∉ S)!
          have hx0Qc : x0 ∈ Qᶜ := Finset.mem_compl.mpr fun h => by
            rcases mem_insert.mp h with h' | h'
            · exact hx0Y (by simp [h'])
            · exact hx0S h'
          have hx2Qc : x2 ∈ Qᶜ := Finset.mem_compl.mpr fun h => by
            rcases mem_insert.mp h with h' | h'
            · exact hx2Y (by simp [h'])
            · exact hx2nS h'
          have hQc1 : Qᶜ.card = 1 := by
            have := Finset.card_pos.mpr ⟨x0, hx0Qc⟩; omega
          obtain ⟨u, hu0, hu_notLeaf⟩ := hex_nonleaf_ne_x0
          have hunS : u.val ∉ S := fun huS => hu_notLeaf (hall_leaf u huS)
          have huQc : u.val ∈ Qᶜ := Finset.mem_compl.mpr fun h => by
            rcases mem_insert.mp h with h' | h'
            · exact (Finset.mem_compl.mp u.property) (by simp [A, h'])
            · exact hunS h'
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hQc1
          rw [hz, mem_singleton] at hx0Qc huQc
          exact hu0 (huQc.trans hx0Qc.symm)
    · -- Case 1: a0 ∉ S and a1 ∉ S (so S ⊆ Y!)
      have hSY : S ⊆ Y := fun w hw => Finset.mem_compl.mpr fun hwA => by
        simp only [A, mem_insert, mem_singleton] at hwA
        rcases hwA with hw0 | hw1
        · exact ha0S (hw0 ▸ hw)
        · exact ha1S (hw1 ▸ hw)
      -- Every y ∈ S must be in {x0, x1} (else y -> a1 ∈ C1, or y = x2 ≠ x0 => x2 -> a0 ∈ C1!)
      have hSsub01 : S ⊆ {x0, x1} := by
        intro y hyS
        have hyY := hSY hyS
        by_cases hy0 : y = x0
        · simp [hy0]
        · by_cases hy1 : y = x1
          · simp [hy1]
          · by_cases hy2 : y = x2
            · -- x2 ≠ x0 so x2 -> a0 ∈ G, and x2' is not a leaf of B1, and x2 ≠ ystar!
              have hC2 : (x2, a0) ∈ C2 := by
                by_contra hn
                exact hnoC1 x2 (hy2 ▸ hyS) a0 ha0S (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy_a0 x2 hx2m (hy2 ▸ hy0)⟩, hn⟩)
              rcases hmem_C2_a0 x2' hC2 with ⟨hL, _⟩ | ⟨_, hEq⟩
              · exact (hx2_notLeaf hL).elim
              · exact (hystar2 hEq.symm).elim
            · exact (hnoC1 y hyS a1 ha1S (hya1_not_C2 y hyY hy0 hy1 hy2)).elim
      -- If x1 ∈ S then x1' is a leaf of B1 (else (x1, a0) ∈ C1 leaves S!)
      have hx1_if_in : x1 ∈ S → isLeaf x1' := fun hx1S => by
        have hC2 : (x1, a0) ∈ C2 := by
          by_contra hn
          exact hnoC1 x1 hx1S a0 ha0S (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy_a0 x1 hx1m hx01.symm⟩, hn⟩)
        rcases hmem_C2_a0 x1' hC2 with ⟨hL, _⟩ | ⟨_, hEq⟩
        · exact hL
        · exact (hystar1 hEq.symm).elim
      by_cases hx1S : x1 ∈ S
      · have hx1L := hx1_if_in hx1S
        have hnotboth : ¬ (G.Adj x1 a0 ∧ G.Adj x1 a1) := fun h =>
          (hT.2 a1 x1 (fun he => hx1Y (by simp [he]))).mp hx1 h.2
        have h2out := houtY_ge_two x1 hx1m hdx1 hnotboth
        have hex_z : (Y.filter (fun z => G.Adj x1 z) \ {x0}).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro he
          have hc := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he)).trans (by simp : ({x0} : Finset V).card ≤ 1)
          omega
        obtain ⟨z, hzm⟩ := hex_z
        have hzY : z ∈ Y := (mem_filter.mp (mem_sdiff.mp hzm).1).1
        have hz_adj : G.Adj x1 z := (mem_filter.mp (mem_sdiff.mp hzm).1).2
        have hzne0 : z ≠ x0 := fun h => (mem_sdiff.mp hzm).2 (mem_singleton.mpr h)
        have hzne1 : z ≠ x1 := fun h => hT.1 x1 (h ▸ hz_adj)
        have hznS : z ∉ S := fun hzS => by
          have := hSsub01 hzS; simp only [mem_insert, mem_singleton] at this
          rcases this with h | h
          · exact hzne0 h
          · exact hzne1 h
        have hC1mem : (x1, z) ∈ C1 :=
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hz_adj⟩, fun hc2 => hx1L ⟨z, hzY⟩ (hmem_C2_Y x1' ⟨z, hzY⟩ hc2)⟩
        exact hnoC1 x1 hx1S z hznS hC1mem
      · -- x1 ∉ S => S = {x0}!
        have hx0S : x0 ∈ S := by
          obtain ⟨w, hwS⟩ := hSne
          have := hSsub01 hwS; simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact hwS
          · exact (hx1S hwS).elim
        by_cases h02 : x0 = x2
        · obtain ⟨z, hz_adj, hz_notB1⟩ := hx0eq_swap h02
          have hzne0 : z.val ≠ x0 := fun h => hT.1 x0 (by rw [h] at hz_adj; exact hz_adj)
          have hznS : z.val ∉ S := fun hzS => by
            have := hSsub01 hzS; simp only [mem_insert, mem_singleton] at this
            rcases this with h | h
            · exact hzne0 h
            · exact hx1S (h ▸ hzS)
          have hC1mem : (x0, z.val) ∈ C1 :=
            mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hz_adj⟩, fun hc2 => hz_notB1 (hmem_C2_Y x0' z hc2)⟩
          exact hnoC1 x0 hx0S z.val hznS hC1mem
        · have hx0C2 : (x0, a1) ∈ C2 := by
            by_contra hn
            exact hnoC1 x0 hx0S a1 ha1S (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy_a1 x0 hx0m hx01 h02⟩, hn⟩)
          have hx0L : isLeaf x0' := (hmem_C2_a1 x0' hx0C2).2
          have hnotboth : ¬ (G.Adj x0 a0 ∧ G.Adj x0 a1) := fun h =>
            (hT.2 a0 x0 (fun he => hx0Y (by simp [he]))).mp hx0 h.1
          have h2out := houtY_ge_two x0 hx0m hdx0 hnotboth
          obtain ⟨z, hzm⟩ := Finset.card_pos.mp (by omega : 0 < (Y.filter (fun z => G.Adj x0 z)).card)
          have hzY : z ∈ Y := (mem_filter.mp hzm).1
          have hz_adj : G.Adj x0 z := (mem_filter.mp hzm).2
          have hzne0 : z ≠ x0 := fun h => hT.1 x0 (h ▸ hz_adj)
          have hznS : z ∉ S := fun hzS => by
            have := hSsub01 hzS; simp only [mem_insert, mem_singleton] at this
            rcases this with h | h
            · exact hzne0 h
            · exact hx1S (h ▸ hzS)
          have hC1mem : (x0, z) ∈ C1 :=
            mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hz_adj⟩, fun hc2 => hx0L ⟨z, hzY⟩ (hmem_C2_Y x0' ⟨z, hzY⟩ hc2)⟩
          exact hnoC1 x0 hx0S z hznS hC1mem
  exact hasSAD_of_disjoint_sets C1 C2 (fun p hp => (mem_filter.mp (mem_sdiff.mp hp).1).2) hC2_adj
    disjoint_sdiff_self_left hC1_strong hC2_strong

/-- Case 4 combined: if `A = {v | outDeg G v = 2}` has `|A| ≥ 2` (and `n ≥ 6`, no 2-arc-cut),
then `G` has a strong arc decomposition. -/
private lemma case4_low_outdeg {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) (h2 : IsKArcStrong G 2) (hno : NoNontrivTwoCut G)
    (hn6 : 6 ≤ Fintype.card V)
    (hA2 : 2 ≤ (univ.filter (fun v : V => outDeg G v = 2)).card) : HasSAD G := by
  classical
  let A := univ.filter (fun v : V => outDeg G v = 2)
  have hA2' : 2 ≤ A.card := hA2
  -- Show |A| <= 3 using tournament_outCut_identity
  have hA_id : 2 * (outCut G A).card + A.card * (A.card - 1) = 4 * A.card := by
    have hid := tournament_outCut_identity hT A
    have hsum : ∑ v ∈ A, outDeg G v = 2 * A.card := by
      calc ∑ v ∈ A, outDeg G v = ∑ _v ∈ A, 2 := Finset.sum_congr rfl fun v hv => (mem_filter.mp hv).2
        _ = 2 * A.card := by simp [mul_comm]
    omega
  have hAle3 : A.card ≤ 3 := by
    by_contra hgt
    have hA4 : 4 ≤ A.card := by omega
    by_cases hA4eq : A.card = 4
    · have hcut : (outCut G A).card = 2 := by rw [hA4eq] at hA_id; omega
      have hAc : 2 ≤ Aᶜ.card := by have := Finset.card_add_card_compl A; omega
      have h3 := hno A (by omega) hAc
      omega
    · have hA5 : 5 ≤ A.card := by omega
      have hprod : 4 * A.card ≤ A.card * (A.card - 1) := by
        calc 4 * A.card = A.card * 4 := mul_comm _ _
          _ ≤ A.card * (A.card - 1) := Nat.mul_le_mul_left _ (by omega)
      have hcut0 : (outCut G A).card = 0 := by omega
      have hAnu : A ≠ univ := by
        intro hAu
        have hid := tournament_outCut_identity hT (univ : Finset V)
        have h0 : outCut G univ = ∅ := by ext p; simp [mem_outCut]
        rw [h0, card_empty, card_univ] at hid
        have hsum : ∑ v : V, outDeg G v = 2 * Fintype.card V := by
          have : ∀ v : V, outDeg G v = 2 := fun v => by
            have hvA : v ∈ A := hAu.symm ▸ mem_univ v
            exact (mem_filter.mp hvA).2
          simp [this, mul_comm]
        rw [hsum] at hid
        have h5 : 5 * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      have h2' := (isKArcStrong_two_iff G).mp h2 A (Finset.card_pos.mp (by omega)) hAnu
      omega
  have hge3_notA : ∀ w : V, w ∉ A → 3 ≤ outDeg G w := fun w hw => by
    have h2' := two_le_outDeg hT h2 (by omega) w
    have hne : outDeg G w ≠ 2 := fun heq => hw (mem_filter.mpr ⟨mem_univ w, heq⟩)
    omega
  -- Helper to extract the two out-neighbors of u ∈ A
  have get_two_outs : ∀ u ∈ A, ∃ y z : V, y ≠ z ∧ G.Adj u y ∧ G.Adj u z := fun u hu => by
    have hc : (univ.filter (fun w => G.Adj u w)).card = 2 := (mem_filter.mp hu).2
    obtain ⟨y, z, hyz, heq⟩ := Finset.card_eq_two.mp hc
    exact ⟨y, z, hyz, (mem_filter.mp (heq ▸ mem_insert_self _ _)).2,
      (mem_filter.mp (heq ▸ mem_insert_of_mem (mem_singleton_self _))).2⟩
  -- Helper to invoke case4_pair given u → v in A with their out-arcs outside A
  have apply_pair : ∀ (u v : V), u ∈ A → v ∈ A → G.Adj u v →
      (∀ w : V, G.Adj u w → w = v ∨ w ∉ A) →
      (∀ w : V, G.Adj v w → w ∉ A) → HasSAD G := by
    intro u v hu hv huv hu_out hv_out
    obtain ⟨p, q, hpq, hup, huq⟩ := get_two_outs u hu
    obtain ⟨x0, hux0, hx0nA⟩ : ∃ x0, G.Adj u x0 ∧ x0 ∉ A := by
      by_cases hp : p = v
      · have hqne : q ≠ v := fun h => hpq (hp.trans h.symm)
        exact ⟨q, huq, (hu_out q huq).resolve_left hqne⟩
      · exact ⟨p, hup, (hu_out p hup).resolve_left hp⟩
    obtain ⟨r, s, hrs, hvr, hvs⟩ := get_two_outs v hv
    have hrnA : r ∉ A := hv_out r hvr
    have hsnA : s ∉ A := hv_out s hvs
    obtain ⟨x1, x2, hx01, hx12, hvx1, hvx2, hx1nA, hx2nA⟩ :
        ∃ x1 x2 : V, x0 ≠ x1 ∧ x1 ≠ x2 ∧ G.Adj v x1 ∧ G.Adj v x2 ∧ x1 ∉ A ∧ x2 ∉ A := by
      by_cases hxr : x0 = r
      · exact ⟨s, r, hxr ▸ hrs, hrs.symm, hvs, hvr, hsnA, hrnA⟩
      · exact ⟨r, s, hxr, hrs, hvr, hvs, hrnA, hsnA⟩
    have hsubA : ({u, v} : Finset V) ⊆ A := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
    have hY4 : 4 ≤ ({u, v}ᶜ : Finset V).card := by
      have h1 := Finset.card_add_card_compl ({u, v} : Finset V)
      have h2' : ({u, v} : Finset V).card = 2 := Finset.card_pair (fun h => hT.1 u (h ▸ huv))
      omega
    exact case4_pair hT h2 hno u v x0 x1 x2 huv hux0 hvx1 hvx2
      (fun hm => hx0nA (hsubA hm)) (fun hm => hx1nA (hsubA hm)) (fun hm => hx2nA (hsubA hm))
      hx01 hx12 (mem_filter.mp hu).2 (mem_filter.mp hv).2
      (hge3_notA x0 hx0nA) (hge3_notA x1 hx1nA) hY4
  by_cases hA2eq : A.card = 2
  · obtain ⟨u, v, huv, hAeq⟩ := Finset.card_eq_two.mp hA2eq
    have hu : u ∈ A := hAeq ▸ mem_insert_self _ _
    have hv : v ∈ A := hAeq ▸ mem_insert_of_mem (mem_singleton_self _)
    by_cases hadj : G.Adj u v
    · refine apply_pair u v hu hv hadj ?_ ?_
      · intro w hw
        by_cases hwA : w ∈ A
        · rw [hAeq, mem_insert, mem_singleton] at hwA
          rcases hwA with hwu | hwv
          · exact (hT.1 u (hwu ▸ hw)).elim
          · exact Or.inl hwv
        · exact Or.inr hwA
      · intro w hw hwA
        rw [hAeq, mem_insert, mem_singleton] at hwA
        rcases hwA with hwu | hwv
        · exact (hT.2 u v huv).mp hadj (hwu ▸ hw)
        · exact hT.1 v (hwv ▸ hw)
    · have hvu : G.Adj v u := (hT.2 v u huv.symm).mpr hadj
      refine apply_pair v u hv hu hvu ?_ ?_
      · intro w hw
        by_cases hwA : w ∈ A
        · rw [hAeq, mem_insert, mem_singleton] at hwA
          rcases hwA with hwu | hwv
          · exact Or.inl hwu
          · exact (hT.1 v (hwv ▸ hw)).elim
        · exact Or.inr hwA
      · intro w hw hwA
        rw [hAeq, mem_insert, mem_singleton] at hwA
        rcases hwA with hwu | hwv
        · exact hT.1 u (hwu ▸ hw)
        · exact (hT.2 v u huv.symm).mp hvu (hwv ▸ hw)
  · -- |A| = 3! Either transitive (has a sink v in A with 0 out-arcs in A, and middle u -> v) or a 3-cycle!
    have hA3eq : A.card = 3 := by omega
    obtain ⟨u, v, w, huv, huw, hvw, hAeq⟩ := Finset.card_eq_three.mp hA3eq
    have hu : u ∈ A := hAeq ▸ by simp
    have hv : v ∈ A := hAeq ▸ by simp
    have hw : w ∈ A := hAeq ▸ by simp
    -- Helper: if A is transitive (a -> b, a -> c, b -> c), apply_pair b c!
    have handle_trans : ∀ a b c : V, A = {a, b, c} → G.Adj a b → G.Adj a c → G.Adj b c → HasSAD G := by
      intro a b c hEq hab hac hbc
      have hb : b ∈ A := hEq ▸ by simp
      have hc : c ∈ A := hEq ▸ by simp
      have hab_ne : a ≠ b := fun h => hT.1 a (h ▸ hab)
      have hac_ne : a ≠ c := fun h => hT.1 a (h ▸ hac)
      have hbc_ne : b ≠ c := fun h => hT.1 b (h ▸ hbc)
      refine apply_pair b c hb hc hbc ?_ ?_
      · intro z hz
        by_cases hzA : z ∈ A
        · rw [hEq] at hzA; simp only [mem_insert, mem_singleton] at hzA
          rcases hzA with hza | hzb | hzc
          · exact ((hT.2 a b hab_ne).mp hab (hza ▸ hz)).elim
          · exact (hT.1 b (hzb ▸ hz)).elim
          · exact Or.inl hzc
        · exact Or.inr hzA
      · intro z hz hzA
        rw [hEq] at hzA; simp only [mem_insert, mem_singleton] at hzA
        rcases hzA with hza | hzb | hzc
        · exact (hT.2 a c hac_ne).mp hac (hza ▸ hz)
        · exact (hT.2 b c hbc_ne).mp hbc (hzb ▸ hz)
        · exact hT.1 c (hzc ▸ hz)
    -- Helper: if A is a 3-cycle (a -> b -> c -> a), call case4_cycle3!
    have handle_cyc : ∀ a b c : V, A = {a, b, c} → G.Adj a b → G.Adj b c → G.Adj c a → HasSAD G := by
      intro a b c hEq hab hbc hca
      have ha : a ∈ A := hEq ▸ by simp
      have hb : b ∈ A := hEq ▸ by simp
      have hc : c ∈ A := hEq ▸ by simp
      have hab_ne : a ≠ b := fun h => hT.1 a (h ▸ hab)
      have hbc_ne : b ≠ c := fun h => hT.1 b (h ▸ hbc)
      have hca_ne : c ≠ a := fun h => hT.1 c (h ▸ hca)
      have get_ext : ∀ p q r : V, p ∈ A → A = {p, q, r} → G.Adj p q → G.Adj r p →
          ∃ x, G.Adj p x ∧ x ∉ ({p, q, r} : Finset V) := by
        intro p q r hp hEp hpq hrp
        obtain ⟨y, z, hyz, hpy, hpz⟩ := get_two_outs p hp
        have hnotr : ∀ t, G.Adj p t → t ≠ r := fun t hpt htr =>
          (hT.2 r p (fun h => hT.1 r (h ▸ hrp))).mp hrp (htr ▸ hpt)
        have hnotp : ∀ t, G.Adj p t → t ≠ p := fun t hpt htp => hT.1 p (htp ▸ hpt)
        by_cases hyq : y = q
        · have hzq : z ≠ q := fun h => hyz (hyq.trans h.symm)
          exact ⟨z, hpz, by simp [hnotp z hpz, hzq, hnotr z hpz]⟩
        · exact ⟨y, hpy, by simp [hnotp y hpy, hyq, hnotr y hpy]⟩
      have hEq1 : A = {b, c, a} := by rw [hEq]; ext t; simp [or_comm, or_left_comm]
      have hEq2 : A = {c, a, b} := by rw [hEq]; ext t; simp [or_comm, or_left_comm]
      obtain ⟨xa, haxa, hxaY⟩ := get_ext a b c ha hEq hab hca
      obtain ⟨xb, hbxb, hxbY⟩ := get_ext b c a hb hEq1 hbc hab
      obtain ⟨xc, hcxc, hxcY⟩ := get_ext c a b hc hEq2 hca hbc
      have hY3 : 3 ≤ ({a, b, c}ᶜ : Finset V).card := by
        have h1 := Finset.card_add_card_compl A
        rw [hA3eq, hEq] at h1
        omega
      exact case4_cycle3 hT h2 hno a b c xa xb xc hab hbc hca haxa hbxb hcxc
        hxaY (by simpa [or_comm, or_left_comm] using hxbY) (by simpa [or_comm, or_left_comm] using hxcY)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hY3
    -- Case split on the 3 edges among {u, v, w}
    by_cases euv : G.Adj u v <;> by_cases evw : G.Adj v w <;> by_cases ewu : G.Adj w u
    · exact handle_cyc u v w hAeq euv evw ewu
    · exact handle_trans u v w hAeq euv ((hT.2 u w huw).mpr ewu) evw
    · exact handle_trans w u v (by rw [hAeq]; ext t; simp [or_comm, or_left_comm])
        ewu ((hT.2 w v hvw.symm).mpr evw) euv
    · exact handle_trans u w v (by rw [hAeq]; ext t; simp [or_comm])
        ((hT.2 u w huw).mpr ewu) euv ((hT.2 w v hvw.symm).mpr evw)
    · exact handle_trans v w u (by rw [hAeq]; ext t; simp [or_comm, or_left_comm])
        evw ((hT.2 v u huv.symm).mpr euv) ewu
    · exact handle_trans v u w (by rw [hAeq]; ext t; simp [or_left_comm])
        ((hT.2 v u huv.symm).mpr euv) evw ((hT.2 u w huw).mpr ewu)
    · exact handle_trans w v u (by rw [hAeq]; ext t; simp [or_comm, or_left_comm])
        ((hT.2 w v hvw.symm).mpr evw) ewu ((hT.2 v u huv.symm).mpr euv)
    · exact handle_cyc u w v (by rw [hAeq]; ext t; simp [or_comm])
        ((hT.2 u w huw).mpr ewu) ((hT.2 w v hvw.symm).mpr evw) ((hT.2 v u huv.symm).mpr euv)

/-! ### Section 7: Case 5 (1-arc-cut in `G - v` with `|X| ≥ 3, |Y| ≥ 3`) -/

private lemma case5_one_arc_cut {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hT : IsTournament G) (h2 : IsKArcStrong G 2) (hno : NoNontrivTwoCut G)
    (v : V) (X Y : Finset V)
    (hvX : v ∉ X) (hvY : v ∉ Y) (hXY_disj : Disjoint X Y)
    (hpart : ∀ w : V, w = v ∨ w ∈ X ∨ w ∈ Y)
    (hX3 : 3 ≤ X.card) (hY3 : 3 ≤ Y.card)
    (x0 y0 : V) (hx0 : x0 ∈ X) (hy0 : y0 ∈ Y) (hxy0 : G.Adj x0 y0)
    (huniq : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → x = x0 ∧ y = y0) : HasSAD G := by
  classical
  -- Every (y, x) ∈ Y × X other than (y0, x0) is an arc of G!
  have hYX_adj : ∀ y ∈ Y, ∀ x ∈ X, (y, x) ≠ (y0, x0) → G.Adj y x := by
    intro y hy x hx hne
    have hyx : y ≠ x := fun h => Finset.disjoint_left.mp hXY_disj hx (h ▸ hy)
    refine (hT.2 y x hyx).mpr fun hxy => ?_
    obtain ⟨hx', hy'⟩ := huniq x hx y hy hxy
    exact hne (Prod.ext hy' hx')
  -- Find p0 ∈ X \ {x0} with p0 → v (since |outCut G X| ≥ 3 and only (x0, y0) goes to Y!)
  have hex_p0 : ∃ p0 ∈ X, p0 ≠ x0 ∧ G.Adj p0 v := by
    have hXc : 2 ≤ Xᶜ.card := by
      have hsub : Y ⊆ Xᶜ := fun y hy => Finset.mem_compl.mpr (Finset.disjoint_right.mp hXY_disj hy)
      exact (by omega : 2 ≤ Y.card).trans (Finset.card_le_card hsub)
    have h3 := hno X (by omega) hXc
    have hsub : outCut G X ⊆ {(x0, y0), (x0, v)} ∪
        ((X.filter (fun p => p ≠ x0 ∧ G.Adj p v)).image (fun p => (p, v))) := by
      intro q hq
      rw [mem_outCut] at hq
      rcases hpart q.2 with h2' | h2' | h2'
      · by_cases hqx : q.1 = x0
        · have hqEq : q = (x0, v) := Prod.ext hqx h2'
          exact mem_union_left _ (by simp [hqEq])
        · exact mem_union_right _ (mem_image.mpr ⟨q.1, mem_filter.mpr ⟨hq.1, hqx, h2' ▸ hq.2.2⟩,
            Prod.ext rfl h2'.symm⟩)
      · exact (hq.2.1 h2').elim
      · obtain ⟨h1', h2''⟩ := huniq q.1 hq.1 q.2 h2' hq.2.2
        have hqEq : q = (x0, y0) := Prod.ext h1' h2''
        exact mem_union_left _ (by simp [hqEq])
    have hc := (h3.trans (Finset.card_le_card hsub)).trans (Finset.card_union_le _ _)
    have hc1 : ({(x0, y0), (x0, v)} : Finset (V × V)).card ≤ 2 := Finset.card_le_two
    have hc2 : ((X.filter (fun p => p ≠ x0 ∧ G.Adj p v)).image (fun p => (p, v))).card ≤
        (X.filter (fun p => p ≠ x0 ∧ G.Adj p v)).card := Finset.card_image_le
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < (X.filter (fun p => p ≠ x0 ∧ G.Adj p v)).card)
    rw [mem_filter] at hp0
    exact ⟨p0, hp0.1, hp0.2.1, hp0.2.2⟩
  -- Find q0 ∈ Y \ {y0} with v → q0 (since |inCut G Y| ≥ 3 and only (x0, y0) comes from X!)
  have hex_q0 : ∃ q0 ∈ Y, q0 ≠ y0 ∧ G.Adj v q0 := by
    have hYc : 2 ≤ Yᶜ.card := by
      have hsub : X ⊆ Yᶜ := fun x hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp hXY_disj hx)
      exact (by omega : 2 ≤ X.card).trans (Finset.card_le_card hsub)
    have h3 := noNontrivTwoCut_inCut hno Y (by omega) hYc
    have hsub : inCut G Y ⊆ {(x0, y0), (v, y0)} ∪
        ((Y.filter (fun q => q ≠ y0 ∧ G.Adj v q)).image (fun q => (v, q))) := by
      intro p hp
      rw [mem_inCut] at hp
      rcases hpart p.1 with h1' | h1' | h1'
      · by_cases hpy : p.2 = y0
        · have hpEq : p = (v, y0) := Prod.ext h1' hpy
          exact mem_union_left _ (by simp [hpEq])
        · exact mem_union_right _ (mem_image.mpr ⟨p.2, mem_filter.mpr ⟨hp.2.1, hpy, h1' ▸ hp.2.2⟩,
            Prod.ext h1'.symm rfl⟩)
      · obtain ⟨h1'', h2''⟩ := huniq p.1 h1' p.2 hp.2.1 hp.2.2
        have hpEq : p = (x0, y0) := Prod.ext h1'' h2''
        exact mem_union_left _ (by simp [hpEq])
      · exact (hp.1 h1').elim
    have hc := (h3.trans (Finset.card_le_card hsub)).trans (Finset.card_union_le _ _)
    have hc1 : ({(x0, y0), (v, y0)} : Finset (V × V)).card ≤ 2 := Finset.card_le_two
    have hc2 : ((Y.filter (fun q => q ≠ y0 ∧ G.Adj v q)).image (fun q => (v, q))).card ≤
        (Y.filter (fun q => q ≠ y0 ∧ G.Adj v q)).card := Finset.card_image_le
    obtain ⟨q0, hq0⟩ := Finset.card_pos.mp (by omega : 0 < (Y.filter (fun q => q ≠ y0 ∧ G.Adj v q)).card)
    rw [mem_filter] at hq0
    exact ⟨q0, hq0.1, hq0.2.1, hq0.2.2⟩
  obtain ⟨p0, hp0X, hp0ne, hp0v⟩ := hex_p0
  obtain ⟨q0, hq0Y, hq0ne, hvq0⟩ := hex_q0
  -- 1. Build Bm0 (in-forest on X ∪ {v} rooted at {v, x0}, containing p0 -> v) and Bm1 (in-branching at {v})!
  let Xv := insert v X
  let vx : ↥Xv := ⟨v, mem_insert_self v X⟩
  let x0x : ↥Xv := ⟨x0, mem_insert_of_mem hx0⟩
  let p0x : ↥Xv := ⟨p0, mem_insert_of_mem hp0X⟩
  have hvx_ne_x0x : vx ≠ x0x := fun h => hvX (by have hv : v = x0 := congrArg Subtype.val h; rw [hv]; exact hx0)
  have hvx_ne_p0x : vx ≠ p0x := fun h => hvX (by have hv : v = p0 := congrArg Subtype.val h; rw [hv]; exact hp0X)
  have hp0x_ne_x0x : p0x ≠ x0x := fun h => hp0ne (congrArg Subtype.val h)
  let V0X : Finset ↥Xv := {vx, x0x, p0x}
  let A0X : Finset (↥Xv × ↥Xv) := {(vx, p0x)}
  let ord0X : ↥Xv → ℕ := fun w => if w = p0x then 1 else 0
  have hV0X_card : V0X.card = 3 := by simp [V0X, hvx_ne_x0x, hvx_ne_p0x, hp0x_ne_x0x.symm]
  obtain ⟨Bm0, Bm1, hA0X_sub, hBm_disj⟩ := lovasz_two_forests_init (indArcs (rev G) Xv)
      {vx, x0x} {vx} V0X A0X ord0X
      (by intro w hw; simp only [V0X, mem_insert, mem_singleton] at hw ⊢; rcases hw with rfl | rfl <;> simp)
      (by intro q hq; rw [mem_singleton.mp hq]; exact mem_indArcs.mpr hp0v)
      (by intro q hq; rw [mem_singleton.mp hq]; exact ⟨by simp [V0X], by simp [V0X]⟩)
      (by intro q hq; rw [mem_singleton.mp hq]; simp [ord0X, hvx_ne_p0x])
      (by intro w _; rw [hV0X_card]; dsimp [ord0X]; split_ifs <;> omega)
      (by intro q hq; rw [mem_singleton.mp hq]; simp [hvx_ne_p0x.symm, hp0x_ne_x0x])
      (by intro q1 h1 q2 h2 _; rw [mem_singleton.mp h1, mem_singleton.mp h2])
      (by intro w hw; simp only [V0X, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨vx, by simp, .refl⟩
          · exact ⟨x0x, by simp, .refl⟩
          · exact ⟨vx, by simp, Relation.ReflTransGen.single (mem_singleton_self _)⟩)
      (by -- hinv_disj: Disjoint W V0X -> v, x0, p0 ∉ W!
        intro W hWne hWV0
        have hvW : vx ∉ W := fun h => Finset.disjoint_left.mp hWV0 h (by simp [V0X])
        have hx0W : x0x ∉ W := fun h => Finset.disjoint_left.mp hWV0 h (by simp [V0X])
        have hd_vx : Disjoint W {vx} := Finset.disjoint_singleton_right.mpr hvW
        simp only [hd_vx, ↓reduceIte, add_zero]
        rw [card_arcInCut_indArcs]
        let WV := W.image Subtype.val
        have hWVne : WV.Nonempty := hWne.image _
        have hvWV : v ∉ WV := fun hm => by obtain ⟨q, hqW, hqv⟩ := mem_image.mp hm; exact hvW ((Subtype.ext hqv : q = vx) ▸ hqW)
        have hx0WV : x0 ∉ WV := fun hm => by obtain ⟨q, hqW, hqv⟩ := mem_image.mp hm; exact hx0W ((Subtype.ext hqv : q = x0x) ▸ hqW)
        have hWVsubX : WV ⊆ X := fun w hw => by
          obtain ⟨q, hqW, rfl⟩ := mem_image.mp hw
          rcases mem_insert.mp q.property with hq | hq
          · exact (hvW ((Subtype.ext hq : q = vx) ▸ hqW)).elim
          · exact hq
        have hsub : (outCut G WV).image Prod.swap ⊆
            ((Xv \ WV) ×ˢ WV).filter (fun p => (rev G).Adj p.1 p.2) := by
          intro p hp; obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
          rw [mem_outCut] at hq
          refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨?_, hq.2.1⟩, hq.1⟩, hq.2.2⟩
          rcases hpart q.2 with h2' | h2' | h2'
          · change q.2 ∈ insert v X; rw [h2']; exact mem_insert_self v X
          · exact mem_insert_of_mem h2'
          · obtain ⟨h1', _⟩ := huniq q.1 (hWVsubX hq.1) q.2 h2' hq.2.2
            exact (hx0WV (h1' ▸ hq.1)).elim
        have h2' := (isKArcStrong_two_iff G).mp h2 WV hWVne (fun h => hvWV (h ▸ mem_univ v))
        rw [← Finset.card_image_of_injective (outCut G WV) Prod.swap_injective] at h2'
        exact h2'.trans (Finset.card_le_card hsub))
      (by -- hinv_meet: ¬ Disjoint W V0X ∧ Disjoint W {vx} -> 1 ≤ arcInCut (D \ {(vx, p0x)}) W!
        intro W hWne _ hWvx
        have hvW : vx ∉ W := Finset.disjoint_singleton_right.mp hWvx
        let WV := W.image Subtype.val
        have hWVne : WV.Nonempty := hWne.image _
        have hvWV : v ∉ WV := fun hm => by obtain ⟨q, hqW, hqv⟩ := mem_image.mp hm; exact hvW ((Subtype.ext hqv : q = vx) ▸ hqW)
        have hWVsubX : WV ⊆ X := fun w hw => by
          obtain ⟨q, hqW, rfl⟩ := mem_image.mp hw
          rcases mem_insert.mp q.property with hq | hq
          · exact (hvW ((Subtype.ext hq : q = vx) ▸ hqW)).elim
          · exact hq
        have hsub : outCut G WV ⊆
            (arcInCut (indArcs (rev G) Xv \ A0X) W).image (fun p => (p.2.val, p.1.val)) ∪
            ((if x0 ∈ WV then {(x0, y0)} else ∅) ∪ (if p0 ∈ WV then {(p0, v)} else ∅)) := by
          intro q hq
          rw [mem_outCut] at hq
          rcases hpart q.2 with h2' | h2' | h2'
          · by_cases hqp : q.1 = p0
            · refine mem_union_right _ (mem_union_right _ ?_)
              have hpW : p0 ∈ WV := hqp ▸ hq.1
              have hqEq : q = (p0, v) := Prod.ext hqp h2'
              simp [hpW, hqEq]
            · refine mem_union_left _ (mem_image.mpr ⟨(vx, ⟨q.1, mem_insert_of_mem (hWVsubX hq.1)⟩), ?_, Prod.ext rfl h2'.symm⟩)
              rw [arcInCut, mem_filter, mem_sdiff]
              refine ⟨⟨mem_indArcs.mpr (by change G.Adj q.1 v; rw [← h2']; exact hq.2.2),
                fun hm => hqp (congrArg Subtype.val (Prod.mk.inj (mem_singleton.mp hm)).2)⟩,
                hvW, ?_⟩
              obtain ⟨r, hrW, hrv⟩ := mem_image.mp hq.1
              exact (Subtype.ext hrv : r = ⟨q.1, mem_insert_of_mem (hWVsubX hq.1)⟩) ▸ hrW
          · refine mem_union_left _ (mem_image.mpr ⟨(⟨q.2, mem_insert_of_mem h2'⟩, ⟨q.1, mem_insert_of_mem (hWVsubX hq.1)⟩), ?_, rfl⟩)
            rw [arcInCut, mem_filter, mem_sdiff]
            refine ⟨⟨mem_indArcs.mpr hq.2.2,
              fun hm => hvX (by have hv : v = q.2 := (congrArg Subtype.val (Prod.mk.inj (mem_singleton.mp hm)).1).symm; rw [hv]; exact h2')⟩,
              fun hm => hq.2.1 (mem_image.mpr ⟨⟨q.2, mem_insert_of_mem h2'⟩, hm, rfl⟩), ?_⟩
            obtain ⟨r, hrW, hrv⟩ := mem_image.mp hq.1
            exact (Subtype.ext hrv : r = ⟨q.1, mem_insert_of_mem (hWVsubX hq.1)⟩) ▸ hrW
          · obtain ⟨h1', h2''⟩ := huniq q.1 (hWVsubX hq.1) q.2 h2' hq.2.2
            refine mem_union_right _ (mem_union_left _ ?_)
            have hxW : x0 ∈ WV := h1' ▸ hq.1
            have hqEq : q = (x0, y0) := Prod.ext h1' h2''
            simp [hxW, hqEq]
        have hU := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hIm : ((arcInCut (indArcs (rev G) Xv \ A0X) W).image (fun p => (p.2.val, p.1.val))).card ≤
            (arcInCut (indArcs (rev G) Xv \ A0X) W).card := Finset.card_image_le
        have hU2 := Finset.card_union_le
          (if x0 ∈ WV then ({(x0, y0)} : Finset (V × V)) else ∅)
          (if p0 ∈ WV then ({(p0, v)} : Finset (V × V)) else ∅)
        by_cases hxW : x0 ∈ WV <;> by_cases hpW : p0 ∈ WV
        · have hWV2 : 2 ≤ WV.card := Finset.one_lt_card.mpr ⟨x0, hxW, p0, hpW, hp0ne.symm⟩
          have hWVc2 : 2 ≤ WVᶜ.card := by
            have hsubY : Y ⊆ WVᶜ := fun y hy => Finset.mem_compl.mpr fun hw =>
              Finset.disjoint_left.mp hXY_disj (hWVsubX hw) hy
            exact (by omega : 2 ≤ Y.card).trans (Finset.card_le_card hsubY)
          have h3 := hno WV hWV2 hWVc2
          simp only [hxW, hpW, ↓reduceIte, card_singleton] at hU hU2
          omega
        · have h2' := (isKArcStrong_two_iff G).mp h2 WV hWVne (fun h => hvWV (h ▸ mem_univ v))
          simp only [hxW, hpW, ↓reduceIte, card_singleton, card_empty, union_empty] at hU hU2
          omega
        · have h2' := (isKArcStrong_two_iff G).mp h2 WV hWVne (fun h => hvWV (h ▸ mem_univ v))
          simp only [hxW, hpW, ↓reduceIte, card_singleton, card_empty, empty_union] at hU hU2
          omega
        · have h2' := (isKArcStrong_two_iff G).mp h2 WV hWVne (fun h => hvWV (h ▸ mem_univ v))
          simp only [hxW, hpW, ↓reduceIte, card_empty, union_empty] at hU hU2
          omega)
  -- 2. Symmetrically build Bp0 (out-forest on Y ∪ {v} rooted at {v, y0}, containing v -> q0) and Bp1 (at {v})!
  let Yv := insert v Y
  let vy : ↥Yv := ⟨v, mem_insert_self v Y⟩
  let y0y : ↥Yv := ⟨y0, mem_insert_of_mem hy0⟩
  let q0y : ↥Yv := ⟨q0, mem_insert_of_mem hq0Y⟩
  have hvy_ne_y0y : vy ≠ y0y := fun h => hvY (by have hv : v = y0 := congrArg Subtype.val h; rw [hv]; exact hy0)
  have hvy_ne_q0y : vy ≠ q0y := fun h => hvY (by have hv : v = q0 := congrArg Subtype.val h; rw [hv]; exact hq0Y)
  have hq0y_ne_y0y : q0y ≠ y0y := fun h => hq0ne (congrArg Subtype.val h)
  let V0Y : Finset ↥Yv := {vy, y0y, q0y}
  let A0Y : Finset (↥Yv × ↥Yv) := {(vy, q0y)}
  let ord0Y : ↥Yv → ℕ := fun w => if w = q0y then 1 else 0
  have hV0Y_card : V0Y.card = 3 := by simp [V0Y, hvy_ne_y0y, hvy_ne_q0y, hq0y_ne_y0y.symm]
  obtain ⟨Bp0, Bp1, hA0Y_sub, hBp_disj⟩ := lovasz_two_forests_init (indArcs G Yv)
      {vy, y0y} {vy} V0Y A0Y ord0Y
      (by intro w hw; simp only [V0Y, mem_insert, mem_singleton] at hw ⊢; rcases hw with rfl | rfl <;> simp)
      (by intro q hq; rw [mem_singleton.mp hq]; exact mem_indArcs.mpr hvq0)
      (by intro q hq; rw [mem_singleton.mp hq]; exact ⟨by simp [V0Y], by simp [V0Y]⟩)
      (by intro q hq; rw [mem_singleton.mp hq]; simp [ord0Y, hvy_ne_q0y])
      (by intro w _; rw [hV0Y_card]; dsimp [ord0Y]; split_ifs <;> omega)
      (by intro q hq; rw [mem_singleton.mp hq]; simp [hvy_ne_q0y.symm, hq0y_ne_y0y])
      (by intro q1 h1 q2 h2 _; rw [mem_singleton.mp h1, mem_singleton.mp h2])
      (by intro w hw; simp only [V0Y, mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact ⟨vy, by simp, .refl⟩
          · exact ⟨y0y, by simp, .refl⟩
          · exact ⟨vy, by simp, Relation.ReflTransGen.single (mem_singleton_self _)⟩)
      (by -- hinv_disj
        intro W hWne hWV0
        have hvW : vy ∉ W := fun h => Finset.disjoint_left.mp hWV0 h (by simp [V0Y])
        have hy0W : y0y ∉ W := fun h => Finset.disjoint_left.mp hWV0 h (by simp [V0Y])
        have hd_vy : Disjoint W {vy} := Finset.disjoint_singleton_right.mpr hvW
        simp only [hd_vy, ↓reduceIte, add_zero]
        rw [card_arcInCut_indArcs]
        let WV := W.image Subtype.val
        have hWVne : WV.Nonempty := hWne.image _
        have hvWV : v ∉ WV := fun hm => by obtain ⟨q, hqW, hqv⟩ := mem_image.mp hm; exact hvW ((Subtype.ext hqv : q = vy) ▸ hqW)
        have hy0WV : y0 ∉ WV := fun hm => by obtain ⟨q, hqW, hqv⟩ := mem_image.mp hm; exact hy0W ((Subtype.ext hqv : q = y0y) ▸ hqW)
        have hWVsubY : WV ⊆ Y := fun w hw => by
          obtain ⟨q, hqW, rfl⟩ := mem_image.mp hw
          rcases mem_insert.mp q.property with hq | hq
          · exact (hvW ((Subtype.ext hq : q = vy) ▸ hqW)).elim
          · exact hq
        have hsub : inCut G WV ⊆ ((Yv \ WV) ×ˢ WV).filter (fun p => G.Adj p.1 p.2) := by
          intro p hp
          rw [mem_inCut] at hp
          refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨?_, hp.1⟩, hp.2.1⟩, hp.2.2⟩
          rcases hpart p.1 with h1' | h1' | h1'
          · exact h1' ▸ mem_insert_self v Y
          · obtain ⟨_, h2'⟩ := huniq p.1 h1' p.2 (hWVsubY hp.2.1) hp.2.2
            exact (hy0WV (h2' ▸ hp.2.1)).elim
          · exact mem_insert_of_mem h1'
        have h2' := isKArcStrong_two_inCut h2 WV hWVne (fun h => hvWV (h ▸ mem_univ v))
        exact h2'.trans (Finset.card_le_card hsub))
      (by -- hinv_meet
        intro W hWne _ hWvy
        have hvW : vy ∉ W := Finset.disjoint_singleton_right.mp hWvy
        let WV := W.image Subtype.val
        have hWVne : WV.Nonempty := hWne.image _
        have hvWV : v ∉ WV := fun hm => by obtain ⟨q, hqW, hqv⟩ := mem_image.mp hm; exact hvW ((Subtype.ext hqv : q = vy) ▸ hqW)
        have hWVsubY : WV ⊆ Y := fun w hw => by
          obtain ⟨q, hqW, rfl⟩ := mem_image.mp hw
          rcases mem_insert.mp q.property with hq | hq
          · exact (hvW ((Subtype.ext hq : q = vy) ▸ hqW)).elim
          · exact hq
        have hsub : inCut G WV ⊆
            (arcInCut (indArcs G Yv \ A0Y) W).image (fun p => (p.1.val, p.2.val)) ∪
            ((if y0 ∈ WV then {(x0, y0)} else ∅) ∪ (if q0 ∈ WV then {(v, q0)} else ∅)) := by
          intro p hp
          rw [mem_inCut] at hp
          rcases hpart p.1 with h1' | h1' | h1'
          · by_cases hpq : p.2 = q0
            · refine mem_union_right _ (mem_union_right _ ?_)
              have hqW : q0 ∈ WV := hpq ▸ hp.2.1
              have hpEq : p = (v, q0) := Prod.ext h1' hpq
              simp [hqW, hpEq]
            · refine mem_union_left _ (mem_image.mpr ⟨(vy, ⟨p.2, mem_insert_of_mem (hWVsubY hp.2.1)⟩), ?_, Prod.ext h1'.symm rfl⟩)
              rw [arcInCut, mem_filter, mem_sdiff]
              refine ⟨⟨mem_indArcs.mpr (by change G.Adj v p.2; rw [← h1']; exact hp.2.2),
                fun hm => hpq (congrArg Subtype.val (Prod.mk.inj (mem_singleton.mp hm)).2)⟩,
                hvW, ?_⟩
              obtain ⟨r, hrW, hrv⟩ := mem_image.mp hp.2.1
              exact (Subtype.ext hrv : r = ⟨p.2, mem_insert_of_mem (hWVsubY hp.2.1)⟩) ▸ hrW
          · obtain ⟨h1'', h2''⟩ := huniq p.1 h1' p.2 (hWVsubY hp.2.1) hp.2.2
            refine mem_union_right _ (mem_union_left _ ?_)
            have hyW : y0 ∈ WV := h2'' ▸ hp.2.1
            have hpEq : p = (x0, y0) := Prod.ext h1'' h2''
            simp [hyW, hpEq]
          · refine mem_union_left _ (mem_image.mpr ⟨(⟨p.1, mem_insert_of_mem h1'⟩, ⟨p.2, mem_insert_of_mem (hWVsubY hp.2.1)⟩), ?_, rfl⟩)
            rw [arcInCut, mem_filter, mem_sdiff]
            refine ⟨⟨mem_indArcs.mpr hp.2.2,
              fun hm => hvY (by have hv : v = p.1 := (congrArg Subtype.val (Prod.mk.inj (mem_singleton.mp hm)).1).symm; rw [hv]; exact h1')⟩,
              fun hm => hp.1 (mem_image.mpr ⟨⟨p.1, mem_insert_of_mem h1'⟩, hm, rfl⟩), ?_⟩
            obtain ⟨r, hrW, hrv⟩ := mem_image.mp hp.2.1
            exact (Subtype.ext hrv : r = ⟨p.2, mem_insert_of_mem (hWVsubY hp.2.1)⟩) ▸ hrW
        have hU := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hIm : ((arcInCut (indArcs G Yv \ A0Y) W).image (fun p => (p.1.val, p.2.val))).card ≤
            (arcInCut (indArcs G Yv \ A0Y) W).card := Finset.card_image_le
        have hU2 := Finset.card_union_le
          (if y0 ∈ WV then ({(x0, y0)} : Finset (V × V)) else ∅)
          (if q0 ∈ WV then ({(v, q0)} : Finset (V × V)) else ∅)
        by_cases hyW : y0 ∈ WV <;> by_cases hqW : q0 ∈ WV
        · have hWV2 : 2 ≤ WV.card := Finset.one_lt_card.mpr ⟨y0, hyW, q0, hqW, hq0ne.symm⟩
          have hWVc2 : 2 ≤ WVᶜ.card := by
            have hsubX : X ⊆ WVᶜ := fun x hx => Finset.mem_compl.mpr fun hw =>
              Finset.disjoint_left.mp hXY_disj hx (hWVsubY hw)
            exact (by omega : 2 ≤ X.card).trans (Finset.card_le_card hsubX)
          have h3 := noNontrivTwoCut_inCut hno WV hWV2 hWVc2
          simp only [hyW, hqW, ↓reduceIte, card_singleton] at hU hU2
          omega
        · have h2' := isKArcStrong_two_inCut h2 WV hWVne (fun h => hvWV (h ▸ mem_univ v))
          simp only [hyW, hqW, ↓reduceIte, card_singleton, card_empty, union_empty] at hU hU2
          omega
        · have h2' := isKArcStrong_two_inCut h2 WV hWVne (fun h => hvWV (h ▸ mem_univ v))
          simp only [hyW, hqW, ↓reduceIte, card_singleton, card_empty, empty_union] at hU hU2
          omega
        · have h2' := isKArcStrong_two_inCut h2 WV hWVne (fun h => hvWV (h ▸ mem_univ v))
          simp only [hyW, hqW, ↓reduceIte, card_empty, union_empty] at hU hU2
          omega)
  -- 3. Bipartite split of (Y × X) \ {(y0, x0)} putting (y0, p0) and (q0, x0) in F0!
  obtain ⟨F0, F1, hF0sub, hF1sub, hFdisj, hy0p0, hq0x0, hF0av, hF1av, hFcovY, hFcovX⟩ :=
    bipartite_split_case5 Y X y0 q0 x0 p0 hy0 hq0Y hq0ne hx0 hp0X hp0ne hY3 hX3
  let C0 := liftRevArcs Bm0.arcs ∪ {(x0, y0)} ∪ liftArcs Bp0.arcs ∪ F0
  let C1 := liftRevArcs Bm1.arcs ∪ liftArcs Bp1.arcs ∪ F1
  -- Disjointness helpers
  have hXvYv_disj : ∀ (A : Finset (↥Xv × ↥Xv)) (B : Finset (↥Yv × ↥Yv)),
      A ⊆ indArcs (rev G) Xv → B ⊆ indArcs G Yv → Disjoint (liftRevArcs A) (liftArcs B) := by
    intro A B hA hB
    rw [Finset.disjoint_left]; intro p hpA hpB
    obtain ⟨hadj, hp1X, hp2X⟩ := liftRevArcs_adj hA p hpA
    obtain ⟨_, hp1Y, hp2Y⟩ := liftArcs_adj hB p hpB
    rcases mem_insert.mp hp1X with h1 | h1 <;> rcases mem_insert.mp hp1Y with h2' | h2'
    · rcases mem_insert.mp hp2X with h3 | h3 <;> rcases mem_insert.mp hp2Y with h4 | h4
      · rw [h1, h3] at hadj; exact hT.1 v hadj
      · exact hvY (h3 ▸ h4)
      · exact hvX (h4 ▸ h3)
      · exact Finset.disjoint_left.mp hXY_disj h3 h4
    · exact hvY (h1 ▸ h2')
    · exact hvX (h2' ▸ h1)
    · exact Finset.disjoint_left.mp hXY_disj h1 h2'
  have hXvF_disj : ∀ (A : Finset (↥Xv × ↥Xv)) (F : Finset (V × V)),
      A ⊆ indArcs (rev G) Xv → F ⊆ Y ×ˢ X → Disjoint (liftRevArcs A) F := by
    intro A F hA hF; rw [Finset.disjoint_left]; intro p hpA hpF
    have hp1X := (liftRevArcs_adj hA p hpA).2.1
    have hp1Y := (mem_product.mp (hF hpF)).1
    rcases mem_insert.mp hp1X with h | h
    · exact hvY (h ▸ hp1Y)
    · exact Finset.disjoint_left.mp hXY_disj h hp1Y
  have hYvF_disj : ∀ (B : Finset (↥Yv × ↥Yv)) (F : Finset (V × V)),
      B ⊆ indArcs G Yv → F ⊆ Y ×ˢ X → Disjoint (liftArcs B) F := by
    intro B F hB hF; rw [Finset.disjoint_left]; intro p hpB hpF
    have hp2Y := (liftArcs_adj hB p hpB).2.2
    have hp2X := (mem_product.mp (hF hpF)).2
    rcases mem_insert.mp hp2Y with h | h
    · exact hvX (h ▸ hp2X)
    · exact Finset.disjoint_left.mp hXY_disj hp2X h
  have hxy0_disj_Xv : ∀ (A : Finset (↥Xv × ↥Xv)), A ⊆ indArcs (rev G) Xv → Disjoint {(x0, y0)} (liftRevArcs A) := by
    intro A hA; rw [Finset.disjoint_singleton_left]; intro hm
    have hp2 := (liftRevArcs_adj hA _ hm).2.2
    rcases mem_insert.mp hp2 with h | h
    · exact hvY (h ▸ hy0)
    · exact Finset.disjoint_left.mp hXY_disj h hy0
  have hxy0_disj_Yv : ∀ (B : Finset (↥Yv × ↥Yv)), B ⊆ indArcs G Yv → Disjoint {(x0, y0)} (liftArcs B) := by
    intro B hB; rw [Finset.disjoint_singleton_left]; intro hm
    have hp1 := (liftArcs_adj hB _ hm).2.1
    rcases mem_insert.mp hp1 with h | h
    · exact hvX (h ▸ hx0)
    · exact Finset.disjoint_left.mp hXY_disj hx0 h
  have hxy0_disj_F1 : Disjoint {(x0, y0)} F1 := by
    rw [Finset.disjoint_singleton_left]; intro hm
    exact Finset.disjoint_left.mp hXY_disj hx0 (mem_product.mp (hF1sub hm)).1
  refine hasSAD_of_disjoint_sets C0 C1 ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [C0, mem_union, mem_singleton] at hp
    rcases hp with ((h | rfl) | h) | h
    · exact (liftRevArcs_adj Bm0.sub p h).1
    · exact hxy0
    · exact (liftArcs_adj Bp0.sub p h).1
    · exact hYX_adj p.1 (mem_product.mp (hF0sub h)).1 p.2 (mem_product.mp (hF0sub h)).2 (hF0av p h)
  · intro p hp
    simp only [C1, mem_union] at hp
    rcases hp with (h | h) | h
    · exact (liftRevArcs_adj Bm1.sub p h).1
    · exact (liftArcs_adj Bp1.sub p h).1
    · exact hYX_adj p.1 (mem_product.mp (hF1sub h)).1 p.2 (mem_product.mp (hF1sub h)).2 (hF1av p h)
  · simp only [C0, C1, Finset.disjoint_union_left]
    simp only [Finset.disjoint_union_right]
    repeat' constructor
    · exact liftRevArcs_disjoint hBm_disj
    · exact hXvYv_disj _ _ Bm0.sub Bp1.sub
    · exact hXvF_disj _ _ Bm0.sub hF1sub
    · exact hxy0_disj_Xv _ Bm1.sub
    · exact hxy0_disj_Yv _ Bp1.sub
    · exact hxy0_disj_F1
    · exact (hXvYv_disj _ _ Bm1.sub Bp0.sub).symm
    · exact liftArcs_disjoint hBp_disj
    · exact hYvF_disj _ _ Bp0.sub hF1sub
    · exact (hXvF_disj _ _ Bm1.sub hF0sub).symm
    · exact (hYvF_disj _ _ Bp1.sub hF0sub).symm
    · exact hFdisj
  · -- C0 strong via hub v (using the 5-cycle v -> q0 -> x0 -> y0 -> p0 -> v!)
    have hBm0_sub : liftRevArcs Bm0.arcs ⊆ C0 :=
      (subset_union_left.trans subset_union_left).trans subset_union_left
    have hxy_mem : (x0, y0) ∈ C0 :=
      ((subset_union_right.trans subset_union_left).trans subset_union_left) (mem_singleton_self _)
    have hBp0_sub : liftArcs Bp0.arcs ⊆ C0 := subset_union_right.trans subset_union_left
    have hF0_sub : F0 ⊆ C0 := subset_union_right
    have evq0 : (ofArcs C0).Adj v q0 :=
      hBp0_sub (mem_image.mpr ⟨(vy, q0y), hA0Y_sub (mem_singleton_self _), rfl⟩)
    have eq0x0 : (ofArcs C0).Adj q0 x0 := hF0_sub hq0x0
    have ex0y0 : (ofArcs C0).Adj x0 y0 := hxy_mem
    have ey0p0 : (ofArcs C0).Adj y0 p0 := hF0_sub hy0p0
    have ep0v : (ofArcs C0).Adj p0 v :=
      hBm0_sub (mem_image.mpr ⟨(vx, p0x), hA0X_sub (mem_singleton_self _), rfl⟩)
    have hv_to_y0 : Relation.ReflTransGen (ofArcs C0).Adj v y0 :=
      ((Relation.ReflTransGen.single evq0).tail eq0x0).tail ex0y0
    have hx0_to_v : Relation.ReflTransGen (ofArcs C0).Adj x0 v :=
      ((Relation.ReflTransGen.single ex0y0).tail ey0p0).tail ep0v
    have hv_to_Y : ∀ y ∈ Y, Relation.ReflTransGen (ofArcs C0).Adj v y := fun y hy => by
      obtain ⟨r, hr, hrv⟩ := Bp0.reach ⟨y, hy |> mem_insert_of_mem⟩
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact liftArcs_reach hBp0_sub hrv
      · exact hv_to_y0.trans (liftArcs_reach hBp0_sub hrv)
    have hX_to_v : ∀ x ∈ X, Relation.ReflTransGen (ofArcs C0).Adj x v := fun x hx => by
      obtain ⟨r, hr, hrv⟩ := Bm0.reach ⟨x, hx |> mem_insert_of_mem⟩
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact liftRevArcs_reach hBm0_sub hrv
      · exact (liftRevArcs_reach hBm0_sub hrv).trans hx0_to_v
    refine isStrong_of_hub v (fun w => ?_) (fun w => ?_)
    · rcases hpart w with rfl | hw | hw
      · exact .refl
      · obtain ⟨y, hy, hyx⟩ := (hFcovX w hw).1
        exact (hv_to_Y y hy).tail (hF0_sub hyx)
      · exact hv_to_Y w hw
    · rcases hpart w with rfl | hw | hw
      · exact .refl
      · exact hX_to_v w hw
      · obtain ⟨x, hx, hyx⟩ := (hFcovY w hw).1
        exact Relation.ReflTransGen.head (hF0_sub hyx) (hX_to_v x hx)
  · -- C1 strong via hub v
    have hBm1_sub : liftRevArcs Bm1.arcs ⊆ C1 := subset_union_left.trans subset_union_left
    have hBp1_sub : liftArcs Bp1.arcs ⊆ C1 := subset_union_right.trans subset_union_left
    have hF1_sub : F1 ⊆ C1 := subset_union_right
    have hv_to_Y : ∀ y ∈ Y, Relation.ReflTransGen (ofArcs C1).Adj v y := fun y hy => by
      obtain ⟨r, hr, hrv⟩ := Bp1.reach ⟨y, mem_insert_of_mem hy⟩
      have hre : r = vy := mem_singleton.mp hr
      subst hre
      exact liftArcs_reach hBp1_sub hrv
    have hX_to_v : ∀ x ∈ X, Relation.ReflTransGen (ofArcs C1).Adj x v := fun x hx => by
      obtain ⟨r, hr, hrv⟩ := Bm1.reach ⟨x, mem_insert_of_mem hx⟩
      have hre : r = vx := mem_singleton.mp hr
      subst hre
      exact liftRevArcs_reach hBm1_sub hrv
    refine isStrong_of_hub v (fun w => ?_) (fun w => ?_)
    · rcases hpart w with rfl | hw | hw
      · exact .refl
      · obtain ⟨y, hy, hyx⟩ := (hFcovX w hw).2
        exact (hv_to_Y y hy).tail (hF1_sub hyx)
      · exact hv_to_Y w hw
    · rcases hpart w with rfl | hw | hw
      · exact .refl
      · exact hX_to_v w hw
      · obtain ⟨x, hx, hyx⟩ := (hFcovY w hw).2
        exact Relation.ReflTransGen.head (hF1_sub hyx) (hX_to_v x hx)

/-! ### Section 8: Main Strong Induction -/

private lemma bang_jensen_yeo_tournaments :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V),
      Fintype.card V = n → IsTournament G → IsKArcStrong G 2 → HasSAD G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G hcard hT h2
    classical
    by_cases hn1 : n ≤ 1
    · exact card_le_one_hasSAD G (by omega)
    · by_cases hn4 : n ≤ 4
      · exact (not_two_arc_strong_of_card_two_to_four hT h2 (by omega) (by omega)).elim
      · by_cases hn5 : n = 5
        · exact card_five_hasSAD hT h2 (by omega)
        · have hn6 : 6 ≤ Fintype.card V := by omega
          -- Induced digraph on V \ {v}
          let Gdel (v : V) : Digraph {w : V // w ≠ v} := { Adj := fun a b => G.Adj a.val b.val }
          -- Case 1: exists v with Gdel v 2-arc-strong
          by_cases hC1 : ∃ v : V, IsKArcStrong (Gdel v) 2
          · obtain ⟨v, hv2⟩ := hC1
            have hTdel : IsTournament (Gdel v) :=
              ⟨fun a => hT.1 a.val, fun a b hab => hT.2 a.val b.val (fun h => hab (Subtype.ext h))⟩
            have hcard_del : Fintype.card {w : V // w ≠ v} = n - 1 := by
              have h1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
              rw [Fintype.card_subtype_compl, h1, hcard]
            have hsub := ih (n - 1) (by omega) {w : V // w ≠ v} (Gdel v) hcard_del hTdel hv2
            exact case1_attach_vertex hT h2 (by omega) v hsub
          · push Not at hC1
            -- Case 2: exists v with Gdel v not strong (cut-vertex!)
            by_cases hC2 : ∃ v : V, ¬ IsStrong (Gdel v)
            · obtain ⟨v, hvns⟩ := hC2
              rw [isStrong_iff_outCut_nonempty] at hvns
              push Not at hvns
              obtain ⟨S', hS'ne, hS'nu, hS'empty⟩ := hvns
              let Y : Finset V := S'.image Subtype.val
              let X : Finset V := S'ᶜ.image Subtype.val
              have hvX : v ∉ X := fun hm => by obtain ⟨q, _, hq⟩ := mem_image.mp hm; exact q.property hq
              have hvY : v ∉ Y := fun hm => by obtain ⟨q, _, hq⟩ := mem_image.mp hm; exact q.property hq
              have hXY_disj : Disjoint X Y := by
                rw [Finset.disjoint_left]; intro w hwX hwY
                obtain ⟨q1, hq1, rfl⟩ := mem_image.mp hwX
                obtain ⟨q2, hq2, hEq⟩ := mem_image.mp hwY
                have : q2 = q1 := Subtype.ext hEq
                exact (Finset.mem_compl.mp hq1) (this ▸ hq2)
              have hpart : ∀ w : V, w = v ∨ w ∈ X ∨ w ∈ Y := fun w => by
                by_cases hwv : w = v
                · exact Or.inl hwv
                · by_cases hwS : (⟨w, hwv⟩ : {u : V // u ≠ v}) ∈ S'
                  · exact Or.inr (Or.inr (mem_image.mpr ⟨⟨w, hwv⟩, hwS, rfl⟩))
                  · exact Or.inr (Or.inl (mem_image.mpr ⟨⟨w, hwv⟩, Finset.mem_compl.mpr hwS, rfl⟩))
              have hXne : X.Nonempty := by
                have hne_c : S'ᶜ.Nonempty := by
                  rw [Finset.nonempty_iff_ne_empty]; intro h
                  exact hS'nu (by rw [← Finset.compl_empty, ← h, compl_compl])
                exact hne_c.image _
              have hYne : Y.Nonempty := hS'ne.image _
              have hnoYX : ∀ y ∈ Y, ∀ x ∈ X, ¬ G.Adj y x := fun y hy x hx hadj => by
                obtain ⟨q1, hq1, rfl⟩ := mem_image.mp hy
                obtain ⟨q2, hq2, rfl⟩ := mem_image.mp hx
                have hmem : (q1, q2) ∈ outCut (Gdel v) S' :=
                  mem_outCut.mpr ⟨hq1, Finset.mem_compl.mp hq2, hadj⟩
                rw [hS'empty] at hmem; simp at hmem
              exact case2_cut_vertex hT h2 v X Y hvX hvY hXY_disj hpart hXne hYne hnoYX
            · push Not at hC2
              -- Case 3: nontrivial 2-arc-cut
              by_cases hC3 : NoNontrivTwoCut G
              · -- Case 4a: |A| >= 2
                let A := univ.filter (fun u : V => outDeg G u = 2)
                let B := univ.filter (fun u : V => inDeg G u = 2)
                by_cases hA2 : 2 ≤ A.card
                · exact case4_low_outdeg hT h2 hC3 hn6 hA2
                · -- Case 4b: |B| >= 2 (by arc reversal!)
                  by_cases hB2 : 2 ≤ B.card
                  · have hC3_rev : NoNontrivTwoCut (rev G) := fun S hS1 hS2 => by
                      rw [card_outCut_rev]; exact noNontrivTwoCut_inCut hC3 S hS1 hS2
                    have hB2_rev : 2 ≤ (univ.filter (fun u : V => outDeg (rev G) u = 2)).card := hB2
                    exact hasSAD_of_rev (case4_low_outdeg (isTournament_rev hT) (isKArcStrong_two_rev h2)
                      hC3_rev hn6 hB2_rev)
                  · -- Case 5: |A| <= 1 and |B| <= 1!
                    have hAle1 : A.card ≤ 1 := by omega
                    have hBle1 : B.card ≤ 1 := by omega
                    -- First show 7 <= Fintype.card V (on n = 6, sum of outDeg >= 2 + 5*3 = 17 > 15!)
                    have hn7 : 7 ≤ Fintype.card V := by
                      by_contra hlt
                      have hn6eq : Fintype.card V = 6 := by omega
                      have hid := tournament_outCut_identity hT (univ : Finset V)
                      have h0 : outCut G univ = ∅ := by ext p; simp [mem_outCut]
                      rw [h0, card_empty, card_univ, hn6eq] at hid
                      have hAc_card : 5 ≤ Aᶜ.card := by have := Finset.card_add_card_compl A; omega
                      have hsum_Ac : 3 * Aᶜ.card ≤ ∑ u ∈ Aᶜ, outDeg G u := by
                        calc 3 * Aᶜ.card = ∑ _u ∈ Aᶜ, 3 := by simp [mul_comm]
                          _ ≤ ∑ u ∈ Aᶜ, outDeg G u := Finset.sum_le_sum fun u hu => by
                            have h2' := two_le_outDeg hT h2 (by omega) u
                            have hne : outDeg G u ≠ 2 := fun h => (Finset.mem_compl.mp hu) (mem_filter.mpr ⟨mem_univ u, h⟩)
                            omega
                      have hsum_A : 2 * A.card ≤ ∑ u ∈ A, outDeg G u := by
                        calc 2 * A.card = ∑ _u ∈ A, 2 := by simp [mul_comm]
                          _ ≤ ∑ u ∈ A, outDeg G u := Finset.sum_le_sum fun u _ => two_le_outDeg hT h2 (by omega) u
                      have htot := Finset.sum_add_sum_compl A (outDeg G)
                      have hcardA := Finset.card_add_card_compl A
                      omega
                    -- Define Covered vertices (size <= 1 + 1 + 2 + 2 = 6 < 7 <= n)!
                    let CovA := A.biUnion (fun a => univ.filter (fun w => G.Adj a w))
                    let CovB := B.biUnion (fun b => univ.filter (fun w => G.Adj w b))
                    let Covered := A ∪ B ∪ CovA ∪ CovB
                    have hCovA_le : CovA.card ≤ 2 := by
                      calc CovA.card ≤ ∑ a ∈ A, (univ.filter (fun w => G.Adj a w)).card := Finset.card_biUnion_le
                        _ = ∑ _a ∈ A, 2 := Finset.sum_congr rfl fun a ha => (mem_filter.mp ha).2
                        _ = 2 * A.card := by simp [mul_comm]
                        _ ≤ 2 := by omega
                    have hCovB_le : CovB.card ≤ 2 := by
                      calc CovB.card ≤ ∑ b ∈ B, (univ.filter (fun w => G.Adj w b)).card := Finset.card_biUnion_le
                        _ = ∑ _b ∈ B, 2 := Finset.sum_congr rfl fun b hb => (mem_filter.mp hb).2
                        _ = 2 * B.card := by simp [mul_comm]
                        _ ≤ 2 := by omega
                    have hCov_le : Covered.card ≤ 6 := by
                      have h1 := Finset.card_union_le (A ∪ B ∪ CovA) CovB
                      have h2' := Finset.card_union_le (A ∪ B) CovA
                      have h3 := Finset.card_union_le A B
                      dsimp only [Covered]
                      omega
                    have hCov_nu : Covered ≠ univ := fun h => by
                      have := congrArg Finset.card h; rw [card_univ] at this; omega
                    have hex_v : Coveredᶜ.Nonempty := by
                      rw [Finset.nonempty_iff_ne_empty]; intro h
                      exact hCov_nu (by rw [← Finset.compl_empty, ← h, compl_compl])
                    obtain ⟨v, hvm⟩ := hex_v
                    have hvCov : v ∉ Covered := Finset.mem_compl.mp hvm
                    have hv_not_outA : ∀ a ∈ A, ¬ G.Adj a v := fun a ha hadj =>
                      hvCov (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ _, hadj⟩⟩)))
                    have hv_not_inB : ∀ b ∈ B, ¬ G.Adj v b := fun b hb hadj =>
                      hvCov (mem_union_right _ (mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨mem_univ _, hadj⟩⟩))
                    -- Every vertex u in Gdel v has outDeg >= 2 and inDeg >= 2!
                    have hdel_out2 : ∀ u : {w : V // w ≠ v}, 2 ≤ outDeg (Gdel v) u := by
                      intro u
                      have hcard_eq : outDeg (Gdel v) u + (if G.Adj u.val v then 1 else 0) = outDeg G u.val := by
                        unfold outDeg
                        have hbij : (univ.filter (fun w : {z : V // z ≠ v} => G.Adj u.val w.val)).card =
                            ((univ.erase v).filter (fun w : V => G.Adj u.val w)).card := by
                          refine Finset.card_bij (fun w _ => w.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
                          · intro w hw; exact mem_filter.mpr ⟨mem_erase.mpr ⟨w.property, mem_univ _⟩, (mem_filter.mp hw).2⟩
                          · intro w hw
                            rw [mem_filter, mem_erase] at hw
                            exact ⟨⟨w, hw.1.1⟩, mem_filter.mpr ⟨mem_univ _, hw.2⟩, rfl⟩
                        rw [hbij]
                        by_cases huv : G.Adj u.val v
                        · have hmem : v ∈ univ.filter (fun w => G.Adj u.val w) := mem_filter.mpr ⟨mem_univ _, huv⟩
                          have heq : (univ.erase v).filter (fun w => G.Adj u.val w) =
                              (univ.filter (fun w => G.Adj u.val w)).erase v := by
                            ext w; simp [and_comm]
                          rw [if_pos huv, heq, Finset.card_erase_add_one hmem]
                        · have heq : (univ.erase v).filter (fun w => G.Adj u.val w) =
                              univ.filter (fun w => G.Adj u.val w) := by
                            ext w; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
                            exact ⟨And.right, fun h => ⟨fun hEq => huv (hEq ▸ h), h⟩⟩
                          rw [if_neg huv, heq, add_zero]
                      have hu2 := two_le_outDeg hT h2 (by omega) u.val
                      by_cases huv : G.Adj u.val v
                      · have hu_notA : u.val ∉ A := fun h => hv_not_outA u.val h huv
                        have hu3 : 3 ≤ outDeg G u.val := by
                          have : outDeg G u.val ≠ 2 := fun h => hu_notA (mem_filter.mpr ⟨mem_univ _, h⟩)
                          omega
                        simp only [if_pos huv] at hcard_eq; omega
                      · simp only [if_neg huv] at hcard_eq; omega
                    have hdel_in2 : ∀ u : {w : V // w ≠ v}, 2 ≤ inDeg (Gdel v) u := by
                      intro u
                      have hcard_eq : inDeg (Gdel v) u + (if G.Adj v u.val then 1 else 0) = inDeg G u.val := by
                        unfold inDeg
                        have hbij : (univ.filter (fun w : {z : V // z ≠ v} => G.Adj w.val u.val)).card =
                            ((univ.erase v).filter (fun w : V => G.Adj w u.val)).card := by
                          refine Finset.card_bij (fun w _ => w.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
                          · intro w hw; exact mem_filter.mpr ⟨mem_erase.mpr ⟨w.property, mem_univ _⟩, (mem_filter.mp hw).2⟩
                          · intro w hw
                            rw [mem_filter, mem_erase] at hw
                            exact ⟨⟨w, hw.1.1⟩, mem_filter.mpr ⟨mem_univ _, hw.2⟩, rfl⟩
                        rw [hbij]
                        by_cases hvu : G.Adj v u.val
                        · have hmem : v ∈ univ.filter (fun w => G.Adj w u.val) := mem_filter.mpr ⟨mem_univ _, hvu⟩
                          have heq : (univ.erase v).filter (fun w => G.Adj w u.val) =
                              (univ.filter (fun w => G.Adj w u.val)).erase v := by
                            ext w; simp [and_comm]
                          rw [if_pos hvu, heq, Finset.card_erase_add_one hmem]
                        · have heq : (univ.erase v).filter (fun w => G.Adj w u.val) =
                              univ.filter (fun w => G.Adj w u.val) := by
                            ext w; simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
                            exact ⟨And.right, fun h => ⟨fun hEq => hvu (hEq ▸ h), h⟩⟩
                          rw [if_neg hvu, heq, add_zero]
                      have hu2 := two_le_inDeg hT h2 (by omega) u.val
                      by_cases hvu : G.Adj v u.val
                      · have hu_notB : u.val ∉ B := fun h => hv_not_inB u.val h hvu
                        have hu3 : 3 ≤ inDeg G u.val := by
                          have : inDeg G u.val ≠ 2 := fun h => hu_notB (mem_filter.mpr ⟨mem_univ _, h⟩)
                          omega
                        simp only [if_pos hvu] at hcard_eq; omega
                      · simp only [if_neg hvu] at hcard_eq; omega
                    -- Gdel v is strong (hC2 v) and NOT 2-arc-strong (hC1 v), so it has a 1-arc-cut S'!
                    have hnot2 := hC1 v
                    rw [isKArcStrong_two_iff] at hnot2
                    push Not at hnot2
                    obtain ⟨S', hS'ne, hS'nu, hS'lt2⟩ := hnot2
                    have hS'pos : 0 < (outCut (Gdel v) S').card :=
                      Finset.card_pos.mpr ((isStrong_iff_outCut_nonempty (Gdel v)).mp (hC2 v) S' hS'ne hS'nu)
                    have hS'cut1 : (outCut (Gdel v) S').card = 1 := by omega
                    have hTdel : IsTournament (Gdel v) :=
                      ⟨fun a => hT.1 a.val, fun a b hab => hT.2 a.val b.val (fun h => hab (Subtype.ext h))⟩
                    -- Prove |S'| >= 3 and |S'ᶜ| >= 3 via tournament_outCut_identity on Gdel v!
                    have hS'3 : 3 ≤ S'.card := by
                      have hid := tournament_outCut_identity hTdel S'
                      rw [hS'cut1] at hid
                      have hsum : 2 * S'.card ≤ ∑ u ∈ S', outDeg (Gdel v) u := by
                        calc 2 * S'.card = ∑ _u ∈ S', 2 := by simp [mul_comm]
                          _ ≤ ∑ u ∈ S', outDeg (Gdel v) u := Finset.sum_le_sum fun u _ => hdel_out2 u
                      by_contra hlt
                      have hle2 : S'.card ≤ 2 := by omega
                      have hprod : S'.card * (S'.card - 1) ≤ S'.card := by
                        calc S'.card * (S'.card - 1) ≤ S'.card * 1 := Nat.mul_le_mul_left _ (by omega)
                          _ = S'.card := mul_one _
                      have hpos := Finset.card_pos.mpr hS'ne
                      omega
                    have hS'c3 : 3 ≤ S'ᶜ.card := by
                      have hid := tournament_outCut_identity (isTournament_rev hTdel) S'ᶜ
                      have hcut_rev : (outCut (rev (Gdel v)) S'ᶜ).card = 1 := by
                        rw [card_outCut_rev, inCut_eq_outCut_compl, compl_compl]
                        exact hS'cut1
                      rw [hcut_rev] at hid
                      have hsum : 2 * S'ᶜ.card ≤ ∑ u ∈ S'ᶜ, outDeg (rev (Gdel v)) u := by
                        calc 2 * S'ᶜ.card = ∑ _u ∈ S'ᶜ, 2 := by simp [mul_comm]
                          _ ≤ ∑ u ∈ S'ᶜ, outDeg (rev (Gdel v)) u := Finset.sum_le_sum fun u _ => hdel_in2 u
                      by_contra hlt
                      have hle2 : S'ᶜ.card ≤ 2 := by omega
                      have hprod : S'ᶜ.card * (S'ᶜ.card - 1) ≤ S'ᶜ.card := by
                        calc S'ᶜ.card * (S'ᶜ.card - 1) ≤ S'ᶜ.card * 1 := Nat.mul_le_mul_left _ (by omega)
                          _ = S'ᶜ.card := mul_one _
                      have hne_c : S'ᶜ.Nonempty := by
                        rw [Finset.nonempty_iff_ne_empty]; intro h
                        exact hS'nu (by rw [← Finset.compl_empty, ← h, compl_compl])
                      have hpos := Finset.card_pos.mpr hne_c
                      omega
                    obtain ⟨e0, he0eq⟩ := Finset.card_eq_one.mp hS'cut1
                    have he0 : e0 ∈ outCut (Gdel v) S' := he0eq ▸ mem_singleton_self e0
                    rw [mem_outCut] at he0
                    let X : Finset V := S'.image Subtype.val
                    let Y : Finset V := S'ᶜ.image Subtype.val
                    have hX3 : 3 ≤ X.card := by rwa [Finset.card_image_of_injective _ Subtype.val_injective]
                    have hY3 : 3 ≤ Y.card := by rwa [Finset.card_image_of_injective _ Subtype.val_injective]
                    have hvX : v ∉ X := fun hm => by obtain ⟨q, _, hq⟩ := mem_image.mp hm; exact q.property hq
                    have hvY : v ∉ Y := fun hm => by obtain ⟨q, _, hq⟩ := mem_image.mp hm; exact q.property hq
                    have hXY_disj : Disjoint X Y := by
                      rw [Finset.disjoint_left]; intro w hwX hwY
                      obtain ⟨q1, hq1, rfl⟩ := mem_image.mp hwX
                      obtain ⟨q2, hq2, hEq⟩ := mem_image.mp hwY
                      have : q2 = q1 := Subtype.ext hEq
                      exact (Finset.mem_compl.mp hq2) (this.symm ▸ hq1)
                    have hpart : ∀ w : V, w = v ∨ w ∈ X ∨ w ∈ Y := fun w => by
                      by_cases hwv : w = v
                      · exact Or.inl hwv
                      · by_cases hwS : (⟨w, hwv⟩ : {u : V // u ≠ v}) ∈ S'
                        · exact Or.inr (Or.inl (mem_image.mpr ⟨⟨w, hwv⟩, hwS, rfl⟩))
                        · exact Or.inr (Or.inr (mem_image.mpr ⟨⟨w, hwv⟩, Finset.mem_compl.mpr hwS, rfl⟩))
                    refine case5_one_arc_cut hT h2 hC3 v X Y hvX hvY hXY_disj hpart hX3 hY3
                      e0.1.val e0.2.val (mem_image.mpr ⟨e0.1, he0.1, rfl⟩)
                      (mem_image.mpr ⟨e0.2, Finset.mem_compl.mpr he0.2.1, rfl⟩) he0.2.2 ?_
                    intro x hx y hy hadj
                    obtain ⟨q1, hq1, rfl⟩ := mem_image.mp hx
                    obtain ⟨q2, hq2, rfl⟩ := mem_image.mp hy
                    have hmem : (q1, q2) ∈ outCut (Gdel v) S' :=
                      mem_outCut.mpr ⟨hq1, Finset.mem_compl.mp hq2, hadj⟩
                    rw [he0eq, mem_singleton] at hmem
                    exact ⟨congrArg (fun p => p.1.val) hmem, congrArg (fun p => p.2.val) hmem⟩
              · -- ¬ NoNontrivTwoCut G -> Case 3!
                unfold NoNontrivTwoCut at hC3
                push Not at hC3
                obtain ⟨S, hS2, hSc2, hlt3⟩ := hC3
                have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
                have hSnu : S ≠ univ := fun h => by
                  have : Sᶜ = ∅ := by rw [h, compl_univ]
                  rw [this] at hSc2; simp at hSc2
                have hge2 := (isKArcStrong_two_iff G).mp h2 S hSne hSnu
                exact case3_two_arc_cut hT h2 S hS2 hSc2 (by omega)

end OMA.P_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1_H1

theorem OMA.solution : OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1.H1 := by
  intro V _ G hT h2
  classical
  exact OMA.P_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1_H1.bang_jensen_yeo_tournaments
    (Fintype.card V) V G rfl hT h2
