import Lowclique355RoundRobinH4Interface
import Lowclique355GeneratorIsomorphismJoin

/-!
# Raw-generator row transport for the 355 lowclique terminals

The forward generator emits raw rows.  This file composes (i) raw-to-canonical isomorphism
certificates, (ii) the cross-catalog join, and (iii) canonical round-robin transport.  Hence an
upstream family only has to be identified with a raw generator row up to vertex relabeling.
-/

namespace Lowclique355GeneratorRowH4Interface

open E19Atomic E19AtomicMask
open Lowclique355RoundRobinCertificates
open Lowclique355RoundRobinH4Interface
open Lowclique355IsomorphismCertificates
open Lowclique355GeneratorIsomorphismJoin

/-- If the large-block subfamily of `H` is a vertex-relabelled copy of a raw forward-generator
row, then the full linear family `H` is properly 13-colorable. -/
theorem color_of_lowclique355_generator_row_reached
    (H : Finset (Finset (Fin 13)))
    (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    {wiso : Nat} {raw can : List Nat}
    (hmemiso : (wiso, raw, can) ∈ lowclique355IsoRows)
    (eraw : Fin 13 ≃ Fin 13)
    (hreached : raw.toFinset.image (decode 13) =
      (H.filter fun A => 3 ≤ A.card).image (Finset.map eraw.toEmbedding)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨wrr, packed, hmemrr⟩ := exists_roundrobin_row_of_mem_isoRows hmemiso
  obtain ⟨eiso, hiso⟩ := iso_of_mem_lowclique355IsoRows hmemiso
  let etotal := eraw.trans eiso
  have hcomp :
      ((H.filter fun A => 3 ≤ A.card).image (Finset.map eraw.toEmbedding)).image
          (Finset.map eiso.toEmbedding) =
        (H.filter fun A => 3 ≤ A.card).image (Finset.map etotal.toEmbedding) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro B hB
    change Finset.map eiso.toEmbedding (Finset.map eraw.toEmbedding B) = Finset.map etotal.toEmbedding B
    rw [Finset.map_map]
    rfl
  have hreachcan : can.toFinset.image (decode 13) =
      (H.filter fun A => 3 ≤ A.card).image (Finset.map etotal.toEmbedding) := by
    calc
      can.toFinset.image (decode 13)
          = (raw.toFinset.image (decode 13)).image (Finset.map eiso.toEmbedding) := hiso
      _ = ((H.filter fun A => 3 ≤ A.card).image (Finset.map eraw.toEmbedding)).image
            (Finset.map eiso.toEmbedding) := by rw [hreached]
      _ = (H.filter fun A => 3 ≤ A.card).image (Finset.map etotal.toEmbedding) := hcomp
  exact color_of_lowclique355_certified_row_reached H hsize hlinear hmemrr etotal hreachcan

#print axioms color_of_lowclique355_generator_row_reached

end Lowclique355GeneratorRowH4Interface
