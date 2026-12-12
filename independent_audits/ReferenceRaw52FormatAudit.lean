import E19m.Sat

/-!
Concrete orientation audit for the authoritative raw52 reference-permutation encoding.

The stream stores permutation labels as thirteen 4-bit nibbles, with the low nibble
assigned to vertex 0.  This differs from the five-bit `pos` packing used by
`MaskPermutationCore`.  This file records one real nonidentity stream example and its
transcoded `pos`/`posEquiv` orientation.
-/

namespace E19ReferenceRaw52FormatAudit

open Finset E19Atomic E19AtomicMask

def raw52Pos (w i : Nat) : Nat := (w >>> (4*i)) % 16

def packPos5 (mp : Fin 13 → Nat) : Nat :=
  (List.finRange 13).foldl (fun acc i => acc + mp i <<< (5*i.val)) 0

/-- First nonidentity reference in the authoritative stream. -/
def rawExample : Nat := 0xcba9876542310

/-- Vertex map of `rawExample`, transcoded to the five-bit `pos` format. -/
def packedExample : Nat := 0xc5a928398a410c20

theorem rawExample_positions :
    (List.finRange 13).map (fun i => raw52Pos rawExample i.val) =
      [0,1,3,2,4,5,6,7,8,9,10,11,12] := by
  decide +kernel

theorem packedExample_positions :
    (List.finRange 13).map (fun i => pos packedExample i.val) =
      [0,1,3,2,4,5,6,7,8,9,10,11,12] := by
  decide +kernel

theorem packedExample_permOK : permOK 13 packedExample = true := by
  decide +kernel

noncomputable def exampleEquiv : Fin 13 ≃ Fin 13 :=
  posEquiv (by decide : 0 < 13) packedExample_permOK

/-- The first raw52 stream example maps labeled row `0xb` (`{0,1,3}`) forward to the
canonical target row `0x7` (`{0,1,2}`). -/
theorem example_applyMask : applyMaskPos 13 packedExample 0xb = 0x7 := by
  decide +kernel

theorem example_forward_row :
    (decode 13 0xb).map exampleEquiv.toEmbedding = decode 13 0x7 := by
  rw [← example_applyMask]
  exact (decode_applyMaskPos (by decide : 0 < 13) packedExample_permOK 0xb).symm

#print axioms rawExample_positions
#print axioms packedExample_positions
#print axioms packedExample_permOK
#print axioms example_applyMask
#print axioms example_forward_row

end E19ReferenceRaw52FormatAudit
