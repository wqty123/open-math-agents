import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Minimal

namespace E19CriticalSubgraph

open scoped Classical

variable {V : Type*} [Fintype V]

/-- The whole graph, viewed as an induced subgraph on `Finset.univ`, is non-`k`-colorable
whenever the original graph is non-`k`-colorable. -/
theorem not_colorable_induce_univ (G : SimpleGraph V) {k : Nat}
    (h : ¬ G.Colorable k) :
    ¬ (G.induce (↑(Finset.univ : Finset V) : Set V)).Colorable k := by
  intro hc
  obtain ⟨C⟩ := hc
  have huniv : (↑(Finset.univ : Finset V) : Set V) = Set.univ := by simp
  rw [huniv] at C
  exact h ⟨C.comp (SimpleGraph.induceUnivIso G).symm.toHom⟩

/-- Every non-`k`-colorable finite graph contains a vertex-minimal non-`k`-colorable
induced subgraph. Equivalently, it contains a `k+1`-critical induced core: the core itself is
not `k`-colorable, while every proper induced subgraph is `k`-colorable. -/
theorem exists_minimal_noncolorable_induced_subgraph (G : SimpleGraph V) (k : Nat)
    (h : ¬ G.Colorable k) :
    ∃ S : Finset V,
      ¬ (G.induce (↑S : Set V)).Colorable k ∧
      ∀ T : Finset V, T ⊂ S → (G.induce (↑T : Set V)).Colorable k := by
  classical
  let Bad : Finset V → Prop := fun S => ¬ (G.induce (↑S : Set V)).Colorable k
  have hubad : Bad Finset.univ := not_colorable_induce_univ G h
  obtain ⟨S,hmin⟩ := exists_minimal_of_wellFoundedLT Bad ⟨Finset.univ,hubad⟩
  refine ⟨S,hmin.1,?_⟩
  intro T hT
  by_contra hbad
  have hTS : T ⊆ S := hT.1
  have hST : S ⊆ T := hmin.2 hbad hTS
  exact hT.2 hST

/-- If deleting `v` is `k`-colorable and `degree v < k`, then the coloring extends to `v`.
This is the standard critical-graph degree lemma. -/
theorem colorable_of_delete_colorable_of_degree_lt {W : Type*} [Fintype W]
    (G : SimpleGraph W) (k : Nat) (v : W)
    (hdeg : G.degree v < k)
    (hc : (G.induce {w | w ≠ v}).Colorable k) :
    G.Colorable k := by
  classical
  obtain ⟨C⟩ := hc
  let colorOfNbr : W → Fin k := fun w =>
    if h : w ≠ v then C ⟨w,h⟩ else ⟨0, by omega⟩
  let used : Finset (Fin k) := (G.neighborFinset v).image colorOfNbr
  have hused_card : used.card ≤ G.degree v := by
    unfold used
    exact (Finset.card_image_le).trans_eq rfl
  have hnot_all : ∃ c : Fin k, c ∉ used := by
    by_contra hnone
    push Not at hnone
    have hsub : (Finset.univ : Finset (Fin k)) ⊆ used := by
      intro c _
      exact hnone c
    have hcard := Finset.card_le_card hsub
    have hku : (Finset.univ : Finset (Fin k)).card = k := by simp
    omega
  obtain ⟨c,hcnot⟩ := hnot_all
  refine ⟨SimpleGraph.Coloring.mk (fun w => if h : w = v then c else C ⟨w,h⟩) ?_⟩
  intro a b hab hceq
  by_cases ha : a = v
  · by_cases hb : b = v
    · subst a; subst b
      exact (G.irrefl hab)
    · subst a
      have hbmem : b ∈ G.neighborFinset v := by
        rw [SimpleGraph.mem_neighborFinset]
        exact hab
      have hbcol : colorOfNbr b = C ⟨b,hb⟩ := by simp [colorOfNbr,hb]
      have hin : C ⟨b,hb⟩ ∈ used := by
        refine Finset.mem_image.mpr ⟨b,hbmem,?_⟩
        exact hbcol
      simp [hb] at hceq
      exact hcnot (hceq ▸ hin)
  · by_cases hb : b = v
    · subst b
      have hamem : a ∈ G.neighborFinset v := by
        rw [SimpleGraph.mem_neighborFinset]
        exact G.adj_symm hab
      have hacol : colorOfNbr a = C ⟨a,ha⟩ := by simp [colorOfNbr,ha]
      have hin : C ⟨a,ha⟩ ∈ used := by
        refine Finset.mem_image.mpr ⟨a,hamem,?_⟩
        exact hacol
      simp [ha] at hceq
      exact hcnot ((hceq.symm) ▸ hin)
    · have hvalid : C ⟨a,ha⟩ ≠ C ⟨b,hb⟩ := by
        apply C.valid
        exact hab
      simp [ha,hb] at hceq
      exact hvalid hceq

/-- Vertex-criticality in the usual coloring sense. -/
def IsVertexCritical {W : Type*} (G : SimpleGraph W) (k : Nat) : Prop :=
  ¬ G.Colorable k ∧ ∀ v : W, (G.induce {w | w ≠ v}).Colorable k

/-- A vertex-critical graph has minimum degree at least `k`. -/
theorem degree_ge_of_isVertexCritical {W : Type*} [Fintype W]
    {G : SimpleGraph W} {k : Nat} (hcrit : IsVertexCritical G k) (v : W) :
    k ≤ G.degree v := by
  by_contra hnot
  have hdeg : G.degree v < k := Nat.lt_of_not_ge hnot
  exact hcrit.1 (colorable_of_delete_colorable_of_degree_lt G k v hdeg (hcrit.2 v))

#print axioms degree_ge_of_isVertexCritical

#print axioms exists_minimal_noncolorable_induced_subgraph
#print axioms colorable_of_delete_colorable_of_degree_lt

end E19CriticalSubgraph
