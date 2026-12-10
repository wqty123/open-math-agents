import HindmanSupport12CertificateGlue

/-!
# Transport of Hindman natural-coordinate colorings back to `Fin 13`

This file isolates the non-enumerative part of the support12 certificate transport: once a
`Fin 13` family has been injectively embedded into positive natural coordinates and colored there,
the proper subtype coloring pulls back along the embedding without any semantic loss.
-/

namespace HindmanFin13ImageTransport

open Finset
open scoped Classical

/-- Palette-bounded version: a Hindman certificate coloring uses colors `<12`, hence is
injective on distinct proper colors exactly after the canonical `Fin 13` coercion. -/
theorem exists_fin13SubtypeColoring_of_natImageColoring_bounded
    (L : Finset (Finset (Fin 13))) (e : Fin 13 ↪ ℕ)
    (c : Finset ℕ → ℕ)
    (hproper : ∀ a ∈ L.image (Finset.map e), ∀ b ∈ L.image (Finset.map e),
      a ≠ b → (a ∩ b).Nonempty → c a ≠ c b)
    (hbound : ∀ a ∈ L.image (Finset.map e), c a < 13) :
    ∃ d : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  refine ⟨fun A => ⟨c (A.val.map e), hbound (A.val.map e) ?_⟩, ?_⟩
  · exact Finset.mem_image.mpr ⟨A.val, A.property, rfl⟩
  intro A B hne hinter
  let a := A.val.map e
  let b := B.val.map e
  have ha : a ∈ L.image (Finset.map e) := Finset.mem_image.mpr ⟨A.val,A.property,rfl⟩
  have hb : b ∈ L.image (Finset.map e) := Finset.mem_image.mpr ⟨B.val,B.property,rfl⟩
  have habne : a ≠ b := by
    intro h
    apply hne
    apply Subtype.ext
    exact Finset.map_injective e h
  have hmeet : (a ∩ b).Nonempty := by
    rcases hinter with ⟨x,hxmem⟩
    have hx := Finset.mem_inter.mp hxmem
    refine ⟨e x, ?_⟩
    rw [Finset.mem_inter]
    constructor
    · exact Finset.mem_map.mpr ⟨x, hx.1, rfl⟩
    · exact Finset.mem_map.mpr ⟨x, hx.2, rfl⟩
  have hc := hproper a ha b hb habne hmeet
  intro heq
  apply hc
  exact congrArg Fin.val heq

/-- Full image-level certificate transport: if the embedded `Fin 13` family satisfies the
residual/star hypotheses of the Hindman support12 certificate glue, then a kernel-checked split
certificate yields the required subtype coloring of the original finite family. -/
theorem exists_fin13SubtypeColoring_of_natImageCertificate
    (L : Finset (Finset (Fin 13))) (e : Fin 13 ↪ ℕ)
    (blocks colors : List Nat) (cstar : Finset ℕ → ℕ)
    (hcert : SplitCert.splitCertificateOK 12 12 blocks colors = true)
    (hres : (L.image (Finset.map e)).filter (fun A => 13 ∉ A) =
      SplitCertificateNatTransport.natCompletionFamily blocks)
    (hstar : ∀ A ∈ L.image (Finset.map e), 13 ∈ A →
      ∃ x : ℕ, 1 ≤ x ∧ x ≤ 12 ∧ A = {x, 13})
    (hcstar : ∀ x : ℕ, 1 ≤ x → x ≤ 12 → cstar {x, 13} = x - 1) :
    ∃ d : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  obtain ⟨c,hproper,_hsplit,hbound⟩ :=
    HindmanSupport12CertificateGlue.exists_fullColoring_of_splitCertificateOK
      (L.image (Finset.map e)) blocks colors hcert hres cstar hstar hcstar
  exact exists_fin13SubtypeColoring_of_natImageColoring_bounded L e c hproper hbound

#print axioms exists_fin13SubtypeColoring_of_natImageCertificate

end HindmanFin13ImageTransport
