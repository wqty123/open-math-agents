import E19m.Sat

/-!
# Sorted row-sequence equality reflection

Catalog rows are stored as strictly increasing lists of encoded line masks.  Under this
canonical order, exact list equality is equivalent to the unordered set equality used by
`satOKSI`; no 8192-bit presence mask is mathematically necessary.
-/

namespace E19SortedRowEqualityReflection

open E19Sat

/-- Strictly sorted row sequences are canonical representatives of their finite line sets. -/
theorem eq_of_sortedLT_of_setEqB {xs ys : List ℕ}
    (hxs : xs.SortedLT) (hys : ys.SortedLT)
    (h : setEqB xs ys = true) : xs = ys := by
  have hset := setEqB_toFinset h
  have hmem : ∀ a, a ∈ xs ↔ a ∈ ys := by
    intro a
    have hs := congrArg (fun s : Finset ℕ => a ∈ s) hset
    simpa [List.mem_toFinset] using hs
  exact (List.perm_ext_iff_of_nodup hxs.nodup hys.nodup).2 hmem |>.eq_of_sortedLE
    hxs.sortedLE hys.sortedLE

/-- Exact sorted-row equality is sound and complete for the unordered checker equality. -/
theorem setEqB_iff_eq_of_sortedLT {xs ys : List ℕ}
    (hxs : xs.SortedLT) (hys : ys.SortedLT) :
    setEqB xs ys = true ↔ xs = ys := by
  constructor
  · exact eq_of_sortedLT_of_setEqB hxs hys
  · intro h
    subst ys
    simp [setEqB]

end E19SortedRowEqualityReflection

#print axioms E19SortedRowEqualityReflection.setEqB_iff_eq_of_sortedLT
