import SplitCertificateNatTransport

/-!
Glue from a kernel-checked split certificate to the Hindman support-twelve one-point endpoint.

The geometric input is a thirteen-point family `L` whose blocks avoiding point `13` are exactly
the positive-position completion family certified by a split certificate.  Blocks through `13`
must be star pairs.  The conclusion is a full proper coloring of `L`.
-/

namespace HindmanSupport12CertificateGlue

open Finset
open scoped Classical
open HindmanSplitColoring
open SplitCertificateNatTransport

theorem exists_fullColoring_of_splitCertificateOK
    (L : Finset (Finset ℕ)) (blocks colors : List Nat)
    (hcert : SplitCert.splitCertificateOK 12 12 blocks colors = true)
    (hres : L.filter (fun A => 13 ∉ A) = natCompletionFamily blocks)
    (cstar : Finset ℕ → ℕ)
    (hstar : ∀ A ∈ L, 13 ∈ A → ∃ x : ℕ, 1 ≤ x ∧ x ≤ 12 ∧ A = {x, 13})
    (hcstar : ∀ x : ℕ, 1 ≤ x → x ≤ 12 → cstar {x, 13} = x - 1) :
    ∃ c : Finset ℕ → ℕ,
      (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∧
      (∀ A ∈ L, Split A (c A)) ∧
      ∀ A ∈ L, c A < 13 := by
  classical
  obtain ⟨f,hpal,hspl,hprop⟩ :=
    exists_natPositive_splitColoring_of_splitCertificateOK blocks colors hcert
  apply exists_hindman_onePointExtension L 12 f cstar hstar hcstar
  · intro A hA hnot
    have hmem : A ∈ natCompletionFamily blocks := by
      rw [← hres]
      exact Finset.mem_filter.mpr ⟨hA, hnot⟩
    exact hpal A hmem
  · intro a ha b hb hna hnb hne hmeet
    have hama : a ∈ natCompletionFamily blocks := by
      rw [← hres]
      exact Finset.mem_filter.mpr ⟨ha, hna⟩
    have hbmb : b ∈ natCompletionFamily blocks := by
      rw [← hres]
      exact Finset.mem_filter.mpr ⟨hb, hnb⟩
    exact hprop a hama b hbmb hne hmeet
  · intro A hA hnot
    have hmem : A ∈ natCompletionFamily blocks := by
      rw [← hres]
      exact Finset.mem_filter.mpr ⟨hA, hnot⟩
    exact hspl A hmem
  · intro A hA hnot x hx
    have hmem : A ∈ natCompletionFamily blocks := by
      rw [← hres]
      exact Finset.mem_filter.mpr ⟨hA, hnot⟩
    exact (mem_natCompletionFamily_pos_bound hmem hx).2

#print axioms exists_fullColoring_of_splitCertificateOK

end HindmanSupport12CertificateGlue
