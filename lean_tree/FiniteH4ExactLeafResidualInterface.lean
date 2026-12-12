import FiniteH4ExactLeafSupportSplitInterface
import HindmanSupport12Reduction

/-!
# Exact finite-H4 leaf interface after the Hindman support-twelve reduction

This file exposes the current remaining endpoint obligations in their sharpest form.  The
support-twelve coloring endpoint is no longer primitive: it is reduced to residual split
colorings of the induced twelve-point deletion spaces.
-/

namespace FiniteH4ExactLeafResidualInterface

open FiniteH4ExactLeafInterface
open FiniteH4SupportSplitIntegration
open FiniteH4SupportSplitSharpened
open FiniteH4ExactLeafSupportSplitInterface
open HindmanSupport12Reduction

/-- The exact upstream finite dense H4 leaf follows from the highclique support-thirteen
endpoint, lowclique forward completeness, the colorable high-pair constructive endpoint,
and residual split colorings in support twelve. -/
theorem finiteDenseH4_of_residualEndpoints
    (hhighclique : HighcliqueExactSupport13Endpoint)
    (hforward : LowcliqueForwardCompletenessSupport13Endpoint)
    (hhighpair : HighPairColorableSupport13ColorableEndpoint)
    (hresidual : ResidualSplit12Endpoint) :
    FiniteDenseH4 := by
  exact finiteDenseH4_of_sharpenedSupportSplitEndpoints hhighclique hforward hhighpair
    (hindmanSupport12Endpoint_of_residualSplit hresidual)

#print axioms finiteDenseH4_of_residualEndpoints

end FiniteH4ExactLeafResidualInterface
