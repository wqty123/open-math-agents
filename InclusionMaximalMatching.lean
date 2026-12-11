import Mathlib.Tactic

/-!
# Inclusion-maximal finite matchings

Pure finite-graph layer used by feedback edge-coloring constructions.  Edges are finsets of
vertices; no geometric or modular structure is needed.
-/

namespace InclusionMaximalMatching

open Finset
open scoped Classical

/-- A finite family of edges is a matching when distinct edges are disjoint. -/
def IsMatching {n : ℕ} (M : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

theorem isMatching_empty {n : ℕ} : IsMatching (∅ : Finset (Finset (Fin n))) := by
  intro e he
  simp at he

theorem isMatching_insert {n : ℕ} {M : Finset (Finset (Fin n))} {e : Finset (Fin n)}
    (hM : IsMatching M) (he : ∀ f ∈ M, Disjoint e f) :
    IsMatching (insert e M) := by
  intro a ha b hb hne
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | haM
  · rcases hb with rfl | hbM
    · exact (hne rfl).elim
    · exact he b hbM
  · rcases hb with rfl | hbM
    · exact (he a haM).symm
    · exact hM a haM b hbM hne

/-- Every finite edge family has an inclusion-maximal matching.  Every unused input edge meets
at least one chosen edge. -/
theorem exists_inclusionMaximal_matching {n : ℕ} (E : Finset (Finset (Fin n))) :
    ∃ M : Finset (Finset (Fin n)),
      M ⊆ E ∧ IsMatching M ∧
      ∀ e ∈ E, e ∉ M → ∃ f ∈ M, ¬ Disjoint e f := by
  classical
  let C : Finset (Finset (Finset (Fin n))) :=
    E.powerset.filter (fun M => IsMatching M)
  have hCnon : C.Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, isMatching_empty⟩
  obtain ⟨M, hMC, hmax⟩ := Finset.exists_maximalFor Finset.card C hCnon
  have hMsub : M ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hMC).1
  have hMmatch : IsMatching M := (Finset.mem_filter.mp hMC).2
  refine ⟨M, hMsub, hMmatch, ?_⟩
  intro e heE henotM
  by_contra hnone
  push Not at hnone
  have hdisj : ∀ f ∈ M, Disjoint e f := fun f hf => hnone f hf
  have hinsmatch : IsMatching (insert e M) := isMatching_insert hMmatch hdisj
  have hinssub : insert e M ⊆ E := by
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxM
    · exact heE
    · exact hMsub hxM
  have hinsC : insert e M ∈ C := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hinssub, hinsmatch⟩
  have hcardle : Finset.card M ≤ Finset.card (insert e M) := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_insert_of_mem hx
  have hcardge := hmax hinsC hcardle
  have hcardins : Finset.card (insert e M) = Finset.card M + 1 :=
    Finset.card_insert_of_notMem henotM
  omega

/-- Positive independence form: no nontrivial input edge lies entirely among vertices untouched
by an inclusion-maximal matching. -/
theorem no_untouched_edge {n : ℕ} {E M : Finset (Finset (Fin n))}
    (_hsub : M ⊆ E) (_hmatch : IsMatching M)
    (hmax : ∀ e ∈ E, e ∉ M → ∃ f ∈ M, ¬ Disjoint e f) :
    ¬ ∃ e : Finset (Fin n), e ∈ E ∧ 2 ≤ e.card ∧
      ∀ x ∈ e, ∀ f ∈ M, x ∉ f := by
  rintro ⟨e, heE, hnontriv, huntouched⟩
  by_cases heM : e ∈ M
  · obtain ⟨x, hx⟩ : ∃ x, x ∈ e := Finset.card_pos.mp (by omega)
    exact huntouched x hx e heM hx
  · obtain ⟨f, hfM, hnotdisj⟩ := hmax e heE heM
    have hinter : (e ∩ f).Nonempty := by
      by_contra hempty
      push Not at hempty
      exact hnotdisj (Finset.disjoint_iff_inter_eq_empty.mpr hempty)
    obtain ⟨x, hx⟩ := hinter
    exact huntouched x (Finset.mem_inter.mp hx).1 f hfM (Finset.mem_inter.mp hx).2

#print axioms exists_inclusionMaximal_matching
#print axioms no_untouched_edge

end InclusionMaximalMatching
