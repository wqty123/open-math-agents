import FiniteH4ExactLeafResidualInterface
import CompatiblePairColoringEndpoint

/-!
# Finite-H4 interface using the compatible pair-coloring endpoint

This packages the current weakest high-pair obligation together with the other finite-H4
endpoints.  The high-pair lane no longer needs labels, anchors, or cyclic arithmetic: a
proper thirteen-coloring of all vertex pairs compatible with the large blocks suffices.
-/

namespace FiniteH4CompatibleEndpointInterface

open FiniteH4ExactLeafInterface
open FiniteH4SupportSplitIntegration
open FiniteH4SupportSplitSharpened
open FiniteH4ExactLeafResidualInterface
open HindmanSupport12Reduction
open CompatiblePairColoringEndpoint

/-- The exact finite dense H4 leaf follows from highclique, lowclique forward completeness,
residual support-twelve split colorings, and the weak compatible pair-coloring endpoint. -/
theorem finiteDenseH4_of_compatiblePairColoringEndpoint
    (hhighclique : HighcliqueExactSupport13Endpoint)
    (hforward : LowcliqueForwardCompletenessSupport13Endpoint)
    (hcompatible : CompatiblePairColoringStructuralEndpoint)
    (hresidual : ResidualSplit12Endpoint) :
    FiniteDenseH4 := by
  exact finiteDenseH4_of_residualEndpoints hhighclique hforward
    (highPairColorableSupport13Endpoint_of_compatiblePairColoring hcompatible) hresidual

#print axioms finiteDenseH4_of_compatiblePairColoringEndpoint

end FiniteH4CompatibleEndpointInterface
