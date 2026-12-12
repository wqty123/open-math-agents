import FiniteH4CanonicalCertificateInterface
import CanonicalTerminalCompletionTransport

/-!
Terminal-row form of the canonical finite-H4 certificate interface.

The actual compressed terminal artifacts are cyclic/modular `termRowOK` rows rather than
explicit `colorCertificateOK` tables.  This wrapper shows that the same enumeration
endpoint closes the finite dense leaf when every canonical row carries an executable
validity proof and a checked terminal row.
-/

namespace FiniteH4TermRowCertificateInterface

open Finset
open FiniteH4MasterIntegration
open FiniteH4ExactLeafInterface
open FiniteH4CanonicalCertificateInterface
open E19Atomic E19AtomicMask E19Split

/-- Terminal obligations for the actual cyclic/modular row format. -/
def DenseCanonicalTermRowEndpoint (RowOK : List Nat → Prop) : Prop :=
  ∀ large : List Nat, RowOK large →
    ∃ w packed : Nat,
      E19ValidBlocksBitsReflection.validBlocksBits large = true ∧
        termRowOK 13 w large packed = true

/-- Enumeration completeness plus kernel-checkable cyclic/modular terminal rows close the
exact finite dense-H4 leaf. -/
theorem finiteDenseH4_of_denseCanonicalTermRowCertificate
    {RowOK : List Nat → Prop}
    (henum : DenseCanonicalEnumerationEndpoint RowOK)
    (hterm : DenseCanonicalTermRowEndpoint RowOK) :
    FiniteDenseH4 := by
  intro L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  have hinput : ExactH4Input L :=
    ⟨hsize, hmax5, hlin, hcov, hcard55, hm6, hm11, hsupport12, hcore, hpairdeg4, hnosharp⟩
  obtain ⟨large,hrow,e,htrans⟩ := henum L hinput
  obtain ⟨w,packed,hvalid,htermrow⟩ := hterm large hrow
  exact CanonicalTerminalCompletionTransport.coverProperColoring_of_exactH4Input_completion_image_termRow_valid
    hinput e large w packed hvalid htrans htermrow

#print axioms finiteDenseH4_of_denseCanonicalTermRowCertificate

end FiniteH4TermRowCertificateInterface
