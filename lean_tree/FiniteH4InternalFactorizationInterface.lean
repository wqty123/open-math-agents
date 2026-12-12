import FiniteH4ExactLeafResidualInterface
import InternalFactorizationEndpoint

/-!
# Finite-H4 interface using the internal factorization endpoint
-/

namespace FiniteH4InternalFactorizationInterface

open FiniteH4ExactLeafInterface
open FiniteH4SupportSplitIntegration
open FiniteH4ExactLeafResidualInterface
open HindmanSupport12Reduction
open InternalFactorizationEndpoint

/-- Exact finite dense H4 follows from highclique, lowclique forward completeness, residual
support-twelve split colorings, and the strong internal factorization endpoint. -/
theorem finiteDenseH4_of_internalFactorizationEndpoint
    (hhighclique : HighcliqueExactSupport13Endpoint)
    (hforward : LowcliqueForwardCompletenessSupport13Endpoint)
    (hinternal : InternalFactorizationStructuralEndpoint)
    (hresidual : ResidualSplit12Endpoint) :
    FiniteDenseH4 := by
  exact finiteDenseH4_of_residualEndpoints hhighclique hforward
    (highPairColorableSupport13Endpoint_of_internalFactorization hinternal) hresidual

#print axioms finiteDenseH4_of_internalFactorizationEndpoint

end FiniteH4InternalFactorizationInterface
