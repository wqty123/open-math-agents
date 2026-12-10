import Order8ComplementCensusOutcome

/-!
# Reflection of normalized complement-cover witnesses

In a max-degree-two complement graph, a five-clique cover can always be normalized to either
three disjoint edges or a triangle plus a disjoint edge.  This file reflects those compact
witnesses into the indexed-cover census outcome.  The permutation ordering makes coverage of
all eight vertices immediate.
-/

namespace Order8CriticalCensus

open scoped Classical in
/-- The five cliques given by three disjoint transpositions and two singletons. -/
def matching3Cover (π : Fin 8 ≃ Fin 8) (i : Fin 5) : Finset (Fin 8) :=
  if i = 0 then {π 0, π 1}
  else if i = 1 then {π 2, π 3}
  else if i = 2 then {π 4, π 5}
  else if i = 3 then {π 6}
  else {π 7}

/-- The five cliques given by a triangle, one disjoint edge, and three singletons. -/
def triangleEdgeCover (π : Fin 8 ≃ Fin 8) (i : Fin 5) : Finset (Fin 8) :=
  if i = 0 then {π 0, π 1, π 2}
  else if i = 1 then {π 3, π 4}
  else if i = 2 then {π 5}
  else if i = 3 then {π 6}
  else {π 7}

theorem matching3Cover_covers (π : Fin 8 ≃ Fin 8) :
    ∀ v : Fin 8, ∃ i : Fin 5, v ∈ matching3Cover π i := by
  intro v
  obtain ⟨a, rfl⟩ := π.surjective v
  fin_cases a
  · use 0
    simp [matching3Cover]
  · use 0
    simp [matching3Cover]
  · use 1
    simp [matching3Cover]
  · use 1
    simp [matching3Cover]
  · use 2
    simp [matching3Cover]
  · use 2
    simp [matching3Cover]
  · use 3
    simp [matching3Cover]
  · use 4
    simp [matching3Cover]

theorem triangleEdgeCover_covers (π : Fin 8 ≃ Fin 8) :
    ∀ v : Fin 8, ∃ i : Fin 5, v ∈ triangleEdgeCover π i := by
  intro v
  obtain ⟨a, rfl⟩ := π.surjective v
  fin_cases a
  · use 0
    simp [triangleEdgeCover]
  · use 0
    simp [triangleEdgeCover]
  · use 0
    simp [triangleEdgeCover]
  · use 1
    simp [triangleEdgeCover]
  · use 1
    simp [triangleEdgeCover]
  · use 2
    simp [triangleEdgeCover]
  · use 3
    simp [triangleEdgeCover]
  · use 4
    simp [triangleEdgeCover]

theorem clique_pair_mem {H : SimpleGraph (Fin 8)} {a b : Fin 8} (h : H.Adj a b)
    (u : Fin 8) (hu : u = a ∨ u = b) (v : Fin 8) (hv : v = a ∨ v = b)
    (hne : u ≠ v) : H.Adj u v := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · contradiction
  · exact h
  · exact h.symm
  · contradiction

theorem clique_triangle_mem {H : SimpleGraph (Fin 8)} {a b c : Fin 8}
    (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c)
    (u : Fin 8) (hu : u = a ∨ u = b ∨ u = c) (v : Fin 8)
    (hv : v = a ∨ v = b ∨ v = c) (hne : u ≠ v) : H.Adj u v := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · contradiction
  · exact hab
  · exact hac
  · exact hab.symm
  · contradiction
  · exact hbc
  · exact hac.symm
  · exact hbc.symm
  · contradiction

theorem clique_singleton_mem {H : SimpleGraph (Fin 8)} {a : Fin 8}
    (u : Fin 8) (hu : u = a) (v : Fin 8) (hv : v = a)
    (hne : u ≠ v) : H.Adj u v := by
  subst u
  subst v
  contradiction

/-- Reflect a normalized three-disjoint-edge witness into the census cover outcome. -/
def criticalOutcome_cover5_of_matching3
    (G : SimpleGraph (Fin 8)) (π : Fin 8 ≃ Fin 8)
    (h01 : Gᶜ.Adj (π 0) (π 1)) (h23 : Gᶜ.Adj (π 2) (π 3))
    (h45 : Gᶜ.Adj (π 4) (π 5)) :
    CriticalComplementOutcome G :=
  CriticalComplementOutcome.cover5 (matching3Cover π) (matching3Cover_covers π) (by
    intro i u hu v hv hne
    fin_cases i <;> simp [matching3Cover] at hu hv ⊢
    · exact clique_pair_mem h01 u hu v hv hne
    · exact clique_pair_mem h23 u hu v hv hne
    · exact clique_pair_mem h45 u hu v hv hne
    · exact clique_singleton_mem (H := Gᶜ) u hu v hv hne
    · exact clique_singleton_mem (H := Gᶜ) u hu v hv hne)

/-- Reflect a normalized triangle-plus-disjoint-edge witness into the census cover outcome. -/
def criticalOutcome_cover5_of_triangleEdge
    (G : SimpleGraph (Fin 8)) (π : Fin 8 ≃ Fin 8)
    (h01 : Gᶜ.Adj (π 0) (π 1)) (h02 : Gᶜ.Adj (π 0) (π 2))
    (h12 : Gᶜ.Adj (π 1) (π 2)) (h34 : Gᶜ.Adj (π 3) (π 4)) :
    CriticalComplementOutcome G :=
  CriticalComplementOutcome.cover5 (triangleEdgeCover π) (triangleEdgeCover_covers π) (by
    intro i u hu v hv hne
    fin_cases i <;> simp [triangleEdgeCover] at hu hv ⊢
    · exact clique_triangle_mem h01 h02 h12 u hu v hv hne
    · exact clique_pair_mem h34 u hu v hv hne
    · exact clique_singleton_mem (H := Gᶜ) u hu v hv hne
    · exact clique_singleton_mem (H := Gᶜ) u hu v hv hne
    · exact clique_singleton_mem (H := Gᶜ) u hu v hv hne)

#print axioms criticalOutcome_cover5_of_matching3
#print axioms criticalOutcome_cover5_of_triangleEdge

#print axioms matching3Cover_covers
#print axioms triangleEdgeCover_covers

end Order8CriticalCensus
