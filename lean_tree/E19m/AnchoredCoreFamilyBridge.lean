import E19m.HighcliqueCensusTransport
import E19m.Mod

/-!
Bridge between the numeric core masks embedded in proofcert bitstreams and the canonical
representative families used by the highclique transport theorem.

`coreCanonicalBlocks` reorders the raw `coreMask` rows by `corePerm`, but both generate the
same unordered six-block family.  The bitstream depends only on this unordered family.
-/

namespace E19AnchoredCoreFamilyBridge

open E19CliqueCoreRepresentatives
open E19HighcliqueCensusTransport

/-- Numeric proofcert mask decoding agrees with the table's `maskToFinset13`. -/
theorem maskToFinset13_eq_decode (m : ℕ) :
    maskToFinset13 m = E19AtomicMask.decode 13 m := by
  ext x
  simp [maskToFinset13, E19AtomicMask.decode, bit, Nat.testBit]

/-- Raw unordered core family decoded from the numeric proofcert table. -/
def rawCoreMaskFamily (ci : Fin 15) : Finset (Finset (Fin 13)) :=
  (Finset.univ : Finset (Fin 6)).image fun j => E19AtomicMask.decode 13 (coreMask ci.1 j.1)

/-- Raw unordered core family in the table's own finset decoding. -/
def rawCoreBlockFamily (ci : Fin 15) : Finset (Finset (Fin 13)) :=
  (Finset.univ : Finset (Fin 6)).image (coreBlocks ci)

/-- Canonical-order permutation does not change the unordered six-block core family. -/
theorem rawCoreBlockFamily_eq_coreCanonicalFamily (ci : Fin 15) :
    rawCoreBlockFamily ci = coreCanonicalFamily ci := by
  fin_cases ci <;> decide

/-- Therefore the numeric masks embedded in proofcert bitstreams reconstruct exactly the
fifteen anchored representative families required by the high-level interface. -/
theorem rawCoreMaskFamily_eq_coreCanonicalFamily (ci : Fin 15) :
    rawCoreMaskFamily ci = coreCanonicalFamily ci := by
  have hraw : rawCoreMaskFamily ci = rawCoreBlockFamily ci := by
    apply Finset.image_congr
    intro j hj
    exact (maskToFinset13_eq_decode (coreMask ci.1 j.1)).symm
  rw [hraw, rawCoreBlockFamily_eq_coreCanonicalFamily ci]

#print axioms rawCoreMaskFamily_eq_coreCanonicalFamily


/-- Semantic state represented by a proofcert trie node: fixed core plus its extension family. -/
def stateOfExtensions (ci : Fin 15) (ext : Finset (Finset (Fin 13))) :
    Finset (Finset (Fin 13)) :=
  rawCoreMaskFamily ci ∪ ext

/-- The empty trie node is exactly the anchored representative root required by `hanchors`. -/
theorem stateOfExtensions_empty_eq_coreCanonicalFamily (ci : Fin 15) :
    stateOfExtensions ci ∅ = coreCanonicalFamily ci := by
  rw [stateOfExtensions, Finset.union_empty]
  exact rawCoreMaskFamily_eq_coreCanonicalFamily ci

#print axioms stateOfExtensions_empty_eq_coreCanonicalFamily

end E19AnchoredCoreFamilyBridge
