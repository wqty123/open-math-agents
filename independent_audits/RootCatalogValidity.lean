import E19m.ValidBiglineCostReflection

open E19ValidBlocksBitsReflection
open E19ValidBiglineCostReflection

namespace E19RootCatalogValidity

/-- The empty/root catalog row is well-formed and valid. -/
theorem wfBlocks_nil : E19Sat.wfBlocks [] = true := rfl

theorem validBlocksBits_nil : E19ValidBlocksBitsReflection.validBlocksBits [] = true := rfl

theorem validBiglineCost_empty :
    ValidBiglineCost (([] : List ℕ).toFinset.image (E19AtomicMask.decode 13)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    simp at hb
  · intro a ha b hb hne
    simp at ha
  · simp [SAT2023EFLInterface.biglineCost]

#print axioms wfBlocks_nil
#print axioms validBlocksBits_nil
#print axioms validBiglineCost_empty

end E19RootCatalogValidity
