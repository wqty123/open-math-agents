import FiniteH4DenseEnumerationBridge
import FiniteH4GreedyColoringInterface

/-!
Final assembly skeleton for the dense H4 case.  Everything is already proved
modulo two computational certificate instances:

1. the internal-catalog scan stream (`satOKScanStream2` over all catalog nodes),
2. the dense-row coloring replay (`DenseCanonicalProperColoringEndpoint`).

Once those are instantiated by the production bitplane shards, `finiteDenseH4`
follows with no further mathematics.
-/

open SizeInterSat FiniteH4DenseEnumerationBridge
open Finset E19Atomic E19AtomicMask E19Sat SizeInterScanSemantics BiglineFamilyBasic MaskValidReflect SizeInterMaskCompute

namespace E19DenseStreamAssembly

/-- The production row filter: union-certified rows with semantic support ≥ 12. -/
def streamRowOK (mem : List Nat → Bool) (bs : List Nat) : Prop :=
  (mem bs = true ∨ terminalRowOK bs = true) ∧
    12 ≤ (CompletableBigline.support (bs.toFinset.image (decode 13))).card

/-- Enumeration endpoint assembled from the v2 stream checker.  The only
data-level premises are the catalog membership of the empty root row and the
kernel-validated stream certificate itself. -/
theorem enumerationEndpoint_of_stream2
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List Nat)}
    (hsat : satOKScanStream2 (candCost (candList [])) perms mem nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ bs, mem bs = true → ∃ ws, (bs, ws) ∈ nodes)
    (hroot : CatalogCertifiedMasks mem ∅) :
    FiniteH4CanonicalCertificateInterface.DenseCanonicalEnumerationEndpoint
      (streamRowOK mem) := by
  apply denseCanonicalEnumeration_of_completableScanCoverage_union mem terminalRowOK
      hroot _ _ _
  · intro R hR
    exact validBigline_of_unionCertifiedScanStream2 hsat hmem R hR
  · intro R x hR hx hc
    exact scanInsertionCoverage_of_satOKScanStream2_unionEndpoint hsat hperm hmem R x hR hx hc
  · intro bs hb m hm
    exact masklt8192_of_unionScanStream2 hsat hmem bs hb m hm

#print axioms enumerationEndpoint_of_stream2

/-- Final assembly: dense H4 follows from the stream certificate plus the dense
coloring replay. -/
theorem finiteDenseH4_of_stream2
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List Nat)}
    (hsat : satOKScanStream2 (candCost (candList [])) perms mem nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ bs, mem bs = true → ∃ ws, (bs, ws) ∈ nodes)
    (hroot : CatalogCertifiedMasks mem ∅)
    (hcolor : FiniteH4GreedyColoringInterface.DenseCanonicalProperColoringEndpoint
      (streamRowOK mem)) :
    FiniteH4ExactLeafInterface.FiniteDenseH4 := by
  exact FiniteH4GreedyColoringInterface.finiteDenseH4_of_denseCanonicalGreedyColoring
    (enumerationEndpoint_of_stream2 hsat hperm hmem hroot) hcolor

#print axioms finiteDenseH4_of_stream2


/-- Data-free row predicate: any valid mask row list with semantic support ≥ 12.
Every union-certified dense row satisfies this, but the predicate itself mentions
no catalog — so enumeration and coloring can be independent reduction siblings. -/
def denseRowOK (bs : List Nat) : Prop :=
  validBlocksBits bs = true ∧
    12 ≤ (CompletableBigline.support (bs.toFinset.image (decode 13))).card

/-- Union-certified dense rows satisfy the data-free predicate. -/
theorem denseRowOK_of_streamRowOK {mem : List Nat → Bool}
    {perms : List Nat}
    {nodes : List (List Nat × List Nat)}
    (hsat : satOKScanStream2 (candCost (candList [])) perms mem nodes = true)
    (hmem : ∀ bs, mem bs = true → ∃ ws, (bs, ws) ∈ nodes)
    : ∀ bs, streamRowOK mem bs → denseRowOK bs := by
  intro bs ⟨hrow, hsupp⟩
  refine ⟨?_, hsupp⟩
  rcases hrow with hb | hb
  · obtain ⟨ws, hws⟩ := hmem bs hb
    have hnode := List.all_eq_true.mp hsat _ hws
    simp only [Bool.and_eq_true] at hnode
    exact hnode.1
  · simp only [terminalRowOK, Bool.and_eq_true] at hb
    exact hb.1

/-- Weaken the enumeration endpoint to the data-free row predicate. -/
theorem enumerationEndpoint_denseRowOK
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List Nat)}
    (hsat : satOKScanStream2 (candCost (candList [])) perms mem nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ bs, mem bs = true → ∃ ws, (bs, ws) ∈ nodes)
    (hroot : CatalogCertifiedMasks mem ∅) :
    FiniteH4CanonicalCertificateInterface.DenseCanonicalEnumerationEndpoint denseRowOK := by
  intro L hinput
  obtain ⟨large, hrow, e, he⟩ := enumerationEndpoint_of_stream2 hsat hperm hmem hroot L hinput
  exact ⟨large, denseRowOK_of_streamRowOK hsat hmem large hrow, e, he⟩

#print axioms enumerationEndpoint_denseRowOK

/-- Data-free final assembly: the two children are completely independent
propositions — one for finite enumeration, one for dense coloring. -/
theorem finiteDenseH4_of_datafree_endpoints
    (henum : FiniteH4CanonicalCertificateInterface.DenseCanonicalEnumerationEndpoint denseRowOK)
    (hcolor : FiniteH4GreedyColoringInterface.DenseCanonicalProperColoringEndpoint denseRowOK) :
    FiniteH4ExactLeafInterface.FiniteDenseH4 :=
  FiniteH4GreedyColoringInterface.finiteDenseH4_of_denseCanonicalGreedyColoring henum hcolor

#print axioms finiteDenseH4_of_datafree_endpoints

end E19DenseStreamAssembly
