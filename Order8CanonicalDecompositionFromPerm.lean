import Order8CanonicalComplementAlignment

/-!
# Canonical complement decomposition from a permutation witness

A finite graph-census certificate naturally outputs a permutation relabelling the complement
onto the canonical `C5 + 3K1` mask.  This file converts that permutation-level output into the
labelled component decomposition consumed by the scalar critical-core interface.
-/

namespace Order8CriticalCensus

/-- Construct the labelled `C5+3K1` decomposition from a permutation-level isomorphism to the
canonical complement mask. -/
def c5IsolatedDecompositionOfCanonicalPerm
    (H : SimpleGraph (Fin 8)) (π : Fin 8 ≃ Fin 8)
    (hiso : ∀ i j : Fin 8, i ≠ j →
      (H.Adj i j ↔ canonicalComplementAdj (π i) (π j) = true)) :
    C5IsolatedDecomposition H where
  cycle a := π.symm (fin5to8 a)
  iso a := π.symm (fin3to8 a)
  label := π
  label_cycle a := by simp
  label_iso a := by simp
  adj_cycle a b hab := by
    let ca := π.symm (fin5to8 a)
    let cb := π.symm (fin5to8 b)
    have hne : ca ≠ cb := by
      intro h
      have hp := congrArg π h
      simp [ca, cb] at hp
      have hv := congrArg Fin.val hp
      simp [fin5to8] at hv
      exact hab (Fin.ext hv)
    change H.Adj ca cb ↔ (b = c5succ a ∨ a = c5succ b)
    rw [hiso ca cb hne]
    simp [ca, cb]
    exact canonicalComplementAdj_cycle a b
  no_cross a b := by
    let ca := π.symm (fin5to8 a)
    let ib := π.symm (fin3to8 b)
    intro hadj
    have hne : ca ≠ ib := by
      intro h
      have hp := congrArg π h
      simp [ca, ib] at hp
      have hv := congrArg Fin.val hp
      simp [fin5to8, fin3to8] at hv
      omega
    have ht : canonicalComplementAdj (π ca) (π ib) = true := by
      exact (hiso ca ib hne).mp hadj
    simp [ca, ib] at ht
    have hf := canonicalComplementAdj_cycle_iso a b
    rw [hf] at ht
    contradiction
  no_iso a b := by
    let ia := π.symm (fin3to8 a)
    let ib := π.symm (fin3to8 b)
    intro hadj
    by_cases hab : a = b
    · subst b
      exact H.irrefl hadj
    · have hne : ia ≠ ib := by
        intro h
        have hp := congrArg π h
        simp [ia, ib] at hp
        have hv := congrArg Fin.val hp
        simp [fin3to8] at hv
        exact hab (Fin.ext hv)
      have ht : canonicalComplementAdj (π ia) (π ib) = true := by
        exact (hiso ia ib hne).mp hadj
      simp [ia, ib] at ht
      have hf := canonicalComplementAdj_iso_iso a b
      rw [hf] at ht
      contradiction

#print axioms c5IsolatedDecompositionOfCanonicalPerm

end Order8CriticalCensus
