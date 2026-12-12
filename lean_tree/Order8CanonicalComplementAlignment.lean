import Order8ComplementCliqueCover
import Order8PointCliqueExtraction

set_option maxRecDepth 1000000

/-!
# Canonical complement alignment

If the complement of an order-eight intersection graph is explicitly decomposed as a five-cycle
plus three isolated vertices, this file transports that decomposition to the canonical order-8
lowclique adjacency masks.  The remaining census bridge only has to produce this concrete
component decomposition; no coloring or exact-cover arithmetic is used here.
-/

namespace Order8CriticalCensus

open E19Order8CoverCounting

/-- Successor around the five-cycle. -/
def c5succ : Fin 5 → Fin 5
  | ⟨0,h⟩ => ⟨1,by decide⟩
  | ⟨1,h⟩ => ⟨2,by decide⟩
  | ⟨2,h⟩ => ⟨3,by decide⟩
  | ⟨3,h⟩ => ⟨4,by decide⟩
  | ⟨4,h⟩ => ⟨0,by decide⟩

/-- Canonical positions `0,…,4` occupied by the complement five-cycle. -/
def fin5to8 (a : Fin 5) : Fin 8 := ⟨a.val, by omega⟩

/-- Canonical positions `5,6,7` occupied by isolated complement vertices. -/
def fin3to8 (a : Fin 3) : Fin 8 := ⟨a.val+5, by omega⟩

/-- Adjacency of the canonical complement `C5 + 3K1`, written in canonical positions. -/
def canonicalComplementAdj (u v : Fin 8) : Bool :=
  if hu : u.val < 5 then
    if hv : v.val < 5 then
      let u5 : Fin 5 := ⟨u.val,hu⟩
      let v5 : Fin 5 := ⟨v.val,hv⟩
      decide (v5 = c5succ u5 ∨ u5 = c5succ v5)
    else false
  else false

theorem canonicalComplementAdj_symm (u v : Fin 8) :
    canonicalComplementAdj u v = canonicalComplementAdj v u := by
  fin_cases u <;> fin_cases v <;> decide

/-- The canonical lowclique mask graph is precisely the complement of `C5+3K1` on distinct
canonical positions. -/
theorem canonical_adj_iff_not_complement (u v : Fin 8) (hne : u ≠ v) :
    adjacent u v = true ↔ (canonicalComplementAdj u v = false) := by
  fin_cases u <;> fin_cases v <;> simp at hne ⊢ <;> decide

theorem canonicalComplementAdj_cycle (a b : Fin 5) :
    canonicalComplementAdj (fin5to8 a) (fin5to8 b) = true ↔
      (b = c5succ a ∨ a = c5succ b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem canonicalComplementAdj_cycle_iso (a : Fin 5) (b : Fin 3) :
    canonicalComplementAdj (fin5to8 a) (fin3to8 b) = false := by
  fin_cases a <;> fin_cases b <;> decide

theorem canonicalComplementAdj_iso_cycle (a : Fin 3) (b : Fin 5) :
    canonicalComplementAdj (fin3to8 a) (fin5to8 b) = false := by
  fin_cases a <;> fin_cases b <;> decide

theorem canonicalComplementAdj_iso_iso (a b : Fin 3) :
    canonicalComplementAdj (fin3to8 a) (fin3to8 b) = false := by
  fin_cases a <;> fin_cases b <;> decide

/-- A labelled decomposition of a graph as a five-cycle plus three isolated vertices.  The
`label` equivalence says which original vertex occupies each canonical position. -/
structure C5IsolatedDecomposition (H : SimpleGraph (Fin 8)) where
  cycle : Fin 5 → Fin 8
  iso : Fin 3 → Fin 8
  label : Fin 8 ≃ Fin 8
  label_cycle : ∀ a, label (cycle a) = fin5to8 a
  label_iso : ∀ a, label (iso a) = fin3to8 a
  adj_cycle : ∀ a b : Fin 5, a ≠ b →
    (H.Adj (cycle a) (cycle b) ↔ (b = c5succ a ∨ a = c5succ b))
  no_cross : ∀ a b, ¬ H.Adj (cycle a) (iso b)
  no_iso : ∀ a b, ¬ H.Adj (iso a) (iso b)

namespace C5IsolatedDecomposition

variable {H : SimpleGraph (Fin 8)} (D : C5IsolatedDecomposition H)

theorem cycle_mem_or_iso_mem (i : Fin 8) :
    (∃ a : Fin 5, i = D.cycle a) ∨ (∃ a : Fin 3, i = D.iso a) := by
  by_cases h : (D.label i).val < 5
  · left
    let a : Fin 5 := ⟨(D.label i).val,h⟩
    refine ⟨a,?_⟩
    apply D.label.injective
    rw [D.label_cycle a]
    rfl
  · right
    have hlt : (D.label i).val - 5 < 3 := by
      have hu := (D.label i).isLt
      omega
    let a : Fin 3 := ⟨(D.label i).val - 5,hlt⟩
    refine ⟨a,?_⟩
    apply D.label.injective
    rw [D.label_iso a]
    ext
    simp [fin3to8, a]
    have hu := (D.label i).isLt
    omega

theorem canonicalComplementAdj_transport (i j : Fin 8) (hne : i ≠ j) :
    H.Adj i j ↔ canonicalComplementAdj (D.label i) (D.label j) = true := by
  rcases D.cycle_mem_or_iso_mem i with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
  rcases D.cycle_mem_or_iso_mem j with ⟨b,rfl⟩ | ⟨b,rfl⟩
  · rw [D.label_cycle a, D.label_cycle b]
    by_cases hab : a = b
    · subst b
      simp at hne
    · rw [D.adj_cycle a b hab]
      exact (canonicalComplementAdj_cycle a b).symm
  · rw [D.label_cycle a, D.label_iso b]
    have hno := D.no_cross a b
    have hfalse := canonicalComplementAdj_cycle_iso a b
    simp [hno, hfalse]
  · rw [D.label_iso a, D.label_cycle b]
    have hno : ¬ H.Adj (D.iso a) (D.cycle b) := by
      intro hh
      exact D.no_cross b a (H.adj_symm hh)
    have hfalse := canonicalComplementAdj_iso_cycle a b
    simp [hno, hfalse]
  · rw [D.label_iso a, D.label_iso b]
    have hno := D.no_iso a b
    have hfalse := canonicalComplementAdj_iso_iso a b
    simp [hno, hfalse]

/-- If `H` is the complement of `G`, a labelled `C5+3K1` decomposition of `H` yields canonical
order-8 lowclique adjacency for `G`, with no further permutation bookkeeping. -/
theorem canonical_alignment_of_complementDecomposition
    {G : SimpleGraph (Fin 8)}
    (D : C5IsolatedDecomposition Gᶜ) (i j : Fin 8) (hne : i ≠ j) :
    G.Adj i j ↔ adjacent (D.label i) (D.label j) = true := by
  have hlabelne : D.label i ≠ D.label j := by
    intro h
    exact hne (D.label.injective h)
  rw [canonical_adj_iff_not_complement (D.label i) (D.label j) hlabelne]
  constructor
  · intro hg
    have hncomp : ¬ Gᶜ.Adj i j := by
      intro hc
      exact hc.2 hg
    have ht := (D.canonicalComplementAdj_transport i j hne)
    cases hb : canonicalComplementAdj (D.label i) (D.label j)
    · rfl
    · exact False.elim (hncomp (ht.mpr hb))
  · intro hfalse
    have hnH : ¬ Gᶜ.Adj i j := by
      intro hh
      have htrue := (D.canonicalComplementAdj_transport i j hne).mp hh
      rw [htrue] at hfalse
      contradiction
    by_contra hgnot
    exact hnH ⟨hne,hgnot⟩

/-- Existential form suitable for the scalar lowclique case split. -/
theorem exists_relabelled_alignment_of_complementDecomposition
    {G : SimpleGraph (Fin 8)}
    (D : C5IsolatedDecomposition Gᶜ) :
    ∃ σ : Fin 8 ≃ Fin 8, ∀ i j : Fin 8, i ≠ j →
      (G.Adj i j ↔ adjacent (σ i) (σ j) = true) :=
  ⟨D.label, fun i j hij => D.canonical_alignment_of_complementDecomposition i j hij⟩

#print axioms canonicalComplementAdj_symm
#print axioms canonical_adj_iff_not_complement
#print axioms C5IsolatedDecomposition.canonicalComplementAdj_transport
#print axioms C5IsolatedDecomposition.canonical_alignment_of_complementDecomposition
#print axioms C5IsolatedDecomposition.exists_relabelled_alignment_of_complementDecomposition

end C5IsolatedDecomposition

end Order8CriticalCensus
