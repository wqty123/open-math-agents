import FiniteH4ExactLeafInterface
import E19m.SplitBridge

/-!
# Canonical certificate interface for finite dense H4

This interface isolates the two genuinely remaining finite-search obligations after
`E19Split.color_of_certificate_blocks_transport`:

* canonical enumeration completeness: every exact dense H4 linear space is a vertex
  relabelling of the pair-completion of one certified list of large-block masks;
* terminal certificates: every canonical row has a packed thirteen-colour
  certificate accepted by the kernel checker.
-/

namespace FiniteH4CanonicalCertificateInterface

open Finset
open scoped Classical
open E19Atomic E19AtomicMask E19Split
open FiniteH4MasterIntegration
open FiniteH4ExactLeafInterface

/-- Enumeration obligation parameterized by the canonical-row predicate.  A row stores
only large masks; its semantic object is the reconstructed pair-completion. -/
def DenseCanonicalEnumerationEndpoint (RowOK : List Nat → Prop) : Prop :=
  ∀ L : Finset (Finset (Fin 13)), ExactH4Input L →
    ∃ large : List Nat, RowOK large ∧
      ∃ e : Fin 13 ≃ Fin 13,
        L = ((completeBlocks 13 large).toFinset.image (decode 13)).image
          (Finset.map e.toEmbedding)

/-- Terminal certificate obligation. -/
def DenseCanonicalColoringEndpoint (RowOK : List Nat → Prop) : Prop :=
  ∀ large : List Nat, RowOK large →
    ∃ packed : Nat,
      colorCertificateOK 13 (completeBlocks 13 large) packed = true

/-- Enumeration completeness plus kernel-checkable row colourings close the exact
finite dense H4 leaf. -/
theorem finiteDenseH4_of_denseCanonicalCertificate
    {RowOK : List Nat → Prop}
    (henum : DenseCanonicalEnumerationEndpoint RowOK)
    (hcolor : DenseCanonicalColoringEndpoint RowOK) :
    FiniteDenseH4 := by
  intro L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  have hinput : ExactH4Input L :=
    ⟨hsize, hmax5, hlin, hcov, hcard55, hm6, hm11, hsupport12, hcore, hpairdeg4, hnosharp⟩
  obtain ⟨large,hrow,e,htrans⟩ := henum L hinput
  obtain ⟨packed,hcert⟩ := hcolor large hrow
  exact color_of_certificate_blocks_transport e L hcert htrans

#print axioms finiteDenseH4_of_denseCanonicalCertificate

end FiniteH4CanonicalCertificateInterface
