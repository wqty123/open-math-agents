import FiniteH4ExactLeafInterface
import FiniteH4SupportSplitSharpened

/-!
# Exact finite-H4 leaf interface for the sharpened support-split endpoints
-/

namespace FiniteH4ExactLeafSupportSplitInterface

open FiniteH4ExactLeafInterface
open FiniteH4SupportSplitIntegration
open FiniteH4SupportSplitSharpened

/-- The exact upstream finite dense H4 leaf follows from the four sharpened support-split
endpoints: highclique support13, lowclique forward support13, colorable high-pair support13,
and Hindman support12. -/
theorem finiteDenseH4_of_sharpenedSupportSplitEndpoints
    (hhighclique : HighcliqueExactSupport13Endpoint)
    (hforward : LowcliqueForwardCompletenessSupport13Endpoint)
    (hhighpair : HighPairColorableSupport13ColorableEndpoint)
    (hhindman : HindmanSupport12Endpoint) :
    FiniteDenseH4 := by
  intro L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  exact color_of_exactH4Input_of_sharpenedSupportSplitEndpoints
    hhighclique hforward hhighpair hhindman L
    ⟨hsize, hmax5, hlin, hcov, hcard55, hm6, hm11, hsupport12, hcore, hpairdeg4, hnosharp⟩

#print axioms finiteDenseH4_of_sharpenedSupportSplitEndpoints

end FiniteH4ExactLeafSupportSplitInterface
