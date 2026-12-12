import BitplaneLaneVaryingPerm
import MaskReferenceBridge

/-!
Semantic reflection of lane-varying reference edges.

A production reference shard validates three local facts plane-wise:
`*` the mux digit planes are a lane-local permutation;
`*` the muxed child planes, possibly shifted by a window delta, equal target planes;
`*` the unpermuted insertion planes are separately validated by scan/set-equality shards.

This file connects the first two facts to the exact `CertOrbit` orbit relation used by
the enumeration interface.
-/

namespace BitplaneLaneVaryingReference

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic BitplaneLaneGeometry
open BitplanePlaneInput BitplaneWindowEquality BitplaneFamilySetEquality
open BitplaneLaneVaryingPerm MaskReferenceBridge PermutationNoOmission PermutationAction
open E19Atomic E19AtomicMask E19BiglineBridge

/-- Decoding the masks derived directly from row planes gives exactly the lane-line
family. -/
theorem maskFamily_masksAtPlanes (rows : List (List Nat)) (lane : Nat) :
    maskFamily (masksAtPlanes rows lane) =
      (rows.map fun lv => laneLine lv lane).toFinset := by
  unfold maskFamily masksAtPlanes
  apply Finset.ext
  intro x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, hmx⟩
    rw [List.mem_toFinset] at hm
    rcases List.mem_map.mp hm with ⟨lv, hlv, rfl⟩
    rw [decode_encode] at hmx
    rw [← hmx]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨lv, hlv, rfl⟩)
  · intro hx
    rw [List.mem_toFinset] at hx
    rcases List.mem_map.mp hx with ⟨lv, hlv, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨encode (laneLine lv lane), ?_, decode_encode _⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨lv, hlv, rfl⟩)

/-- Row-wise mux reflection lifted to a `permFamily` equality on decoded mask families. -/
theorem permFamily_symm_maskFamily_muxRows {width lane : Nat}
    (e : Fin 13 ≃ Fin 13) (rows : List (List Nat)) (pdigs : List (List Nat))
    (hrow : ∀ lv ∈ rows,
      laneLine (muxRowPlanes (fullMask width) lv pdigs) lane =
        (laneLine lv lane).map e.symm.toEmbedding) :
    permFamily e.symm (maskFamily (masksAtPlanes rows lane)) =
      maskFamily (masksAtPlanes (muxRowsPlanes (fullMask width) rows pdigs) lane) := by
  rw [maskFamily_masksAtPlanes, maskFamily_masksAtPlanes]
  rw [permFamily_eq_img]
  unfold muxRowsPlanes
  apply Finset.ext
  intro x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, hax⟩
    rw [List.mem_toFinset] at ha
    rcases List.mem_map.mp ha with ⟨lv, hlv, rfl⟩
    have hm := hrow lv hlv
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨muxRowPlanes (fullMask width) lv pdigs, List.mem_map.mpr ⟨lv, hlv, rfl⟩, ?_⟩
    rw [hm]
    rw [← hax]
  · intro hx
    rw [List.mem_toFinset] at hx
    rcases List.mem_map.mp hx with ⟨mlv, hmlv, rfl⟩
    rcases List.mem_map.mp hmlv with ⟨lv, hlv, rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨laneLine lv lane, ?_, ?_⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨lv, hlv, rfl⟩)
    · rw [hrow lv hlv]

/-- Exact orbit meaning of a lane-varying reference edge.  The reference comparison is
allowed to use a positive window shift `d`: lane `lane` of the target planes is compared
with lane `lane+d` of the muxed child planes. -/
theorem certOrbit_of_laneVaryingReferenceEdge
    (Certified : Finset (Finset (Fin 13)) → Prop)
    {width lane d : Nat} (hl : lane < width) (hld : lane + d < width)
    (queryRows targetRows : List (List Nat)) (pdigs : List (List Nat))
    (hlenpdigs : pdigs.length = 13)
    (hpermvalid : permValidPlane (fullMask width) pdigs = fullMask width)
    (hlenrows : (muxRowsPlanes (fullMask width) queryRows pdigs).length = targetRows.length)
    (href : referenceEqPlane (fullMask width) d
      (muxRowsPlanes (fullMask width) queryRows pdigs) targetRows = fullMask width)
    (hrep : Certified (maskFamily (masksAtPlanes targetRows lane))) :
    CertOrbit Certified (maskFamily (masksAtPlanes queryRows (lane + d))) := by
  have hpermbit : laneBit (permValidPlane (fullMask width) pdigs) (lane+d) = true := by
    rw [hpermvalid]
    exact laneBit_fullMask hld
  rcases exists_equiv_of_permValidPlane hld hlenpdigs hpermbit with ⟨e, he⟩
  have hrow : ∀ lv ∈ queryRows,
      laneLine (muxRowPlanes (fullMask width) lv pdigs) (lane+d) =
        (laneLine lv (lane+d)).map e.symm.toEmbedding := by
    intro lv hlv
    exact laneLine_muxRowPlanes_eq_perm_symm_of_digitEquiv hld lv hlenpdigs hpermbit e he
  have hperm := permFamily_symm_maskFamily_muxRows e queryRows pdigs hrow
  have hrefbit : laneBit (referenceEqPlane (fullMask width) d
      (muxRowsPlanes (fullMask width) queryRows pdigs) targetRows) lane = true := by
    rw [href]
    exact laneBit_fullMask hl
  have hmaskseq : masksAtPlanes (muxRowsPlanes (fullMask width) queryRows pdigs) (lane+d) =
      masksAtPlanes targetRows lane :=
    masksAtPlanes_shift_eq_of_laneBit_referenceEqPlane hl hlenrows hrefbit
  have htarget : maskFamily (masksAtPlanes (muxRowsPlanes (fullMask width) queryRows pdigs) (lane+d)) =
      maskFamily (masksAtPlanes targetRows lane) := congrArg maskFamily hmaskseq
  have hmap : permFamily e.symm (maskFamily (masksAtPlanes queryRows (lane+d))) =
      maskFamily (masksAtPlanes targetRows lane) := by
    rw [hperm, htarget]
  exact certOrbit_of_referenceEdge Certified e.symm hrep hmap

#print axioms BitplaneLaneVaryingReference.maskFamily_masksAtPlanes
#print axioms BitplaneLaneVaryingReference.permFamily_symm_maskFamily_muxRows
#print axioms BitplaneLaneVaryingReference.certOrbit_of_laneVaryingReferenceEdge


/-- Plane-input insertion rows decode to exactly the semantic `insert` of the candidate
line into the parent line family. -/
theorem maskFamily_masksAtPlanes_insert (rows : List (List Nat)) (cv : List Nat) (lane : Nat) :
    maskFamily (masksAtPlanes (rows ++ [cv]) lane) =
      insert (laneLine cv lane) (maskFamily (masksAtPlanes rows lane)) := by
  rw [maskFamily_masksAtPlanes, maskFamily_masksAtPlanes]
  simp

/-- Complete scan-step orbit reflection for one lane-varying reference witness.  The
left input is the semantic insertion `insert x R`; unordered set-equality planes identify
it with the unpermuted query family, and the mux/window planes identify a permutation of
that query family with the certified target representative. -/
theorem certOrbit_insert_of_laneVaryingReferenceEdge
    (Certified : Finset (Finset (Fin 13)) → Prop)
    {width lane d : Nat} (hl : lane < width) (hld : lane + d < width)
    (parentRows : List (List Nat)) (cv : List Nat)
    (queryRows targetRows : List (List Nat)) (pdigs : List (List Nat))
    (hlenpdigs : pdigs.length = 13)
    (hinserteq : familySetEqPlane (fullMask width) (parentRows ++ [cv]) queryRows = fullMask width)
    (hpermvalid : permValidPlane (fullMask width) pdigs = fullMask width)
    (hlenrows : (muxRowsPlanes (fullMask width) queryRows pdigs).length = targetRows.length)
    (href : referenceEqPlane (fullMask width) d
      (muxRowsPlanes (fullMask width) queryRows pdigs) targetRows = fullMask width)
    (hrep : Certified (maskFamily (masksAtPlanes targetRows lane))) :
    CertOrbit Certified
      (insert (laneLine cv (lane+d)) (maskFamily (masksAtPlanes parentRows (lane+d)))) := by
  have horbit := certOrbit_of_laneVaryingReferenceEdge Certified hl hld queryRows targetRows pdigs
    hlenpdigs hpermvalid hlenrows href hrep
  have hinsbit : laneBit (familySetEqPlane (fullMask width) (parentRows ++ [cv]) queryRows) (lane+d) = true := by
    rw [hinserteq]
    exact laneBit_fullMask hld
  have hlines := laneLines_toFinset_eq_of_laneBit_familySetEqPlane hld hinsbit
  have hqeq : maskFamily (masksAtPlanes queryRows (lane+d)) =
      insert (laneLine cv (lane+d)) (maskFamily (masksAtPlanes parentRows (lane+d))) := by
    rw [← maskFamily_masksAtPlanes_insert parentRows cv (lane+d)]
    rw [maskFamily_masksAtPlanes queryRows (lane+d),
      maskFamily_masksAtPlanes (parentRows ++ [cv]) (lane+d)]
    exact hlines.symm
  rw [← hqeq]
  exact horbit

#print axioms BitplaneLaneVaryingReference.maskFamily_masksAtPlanes_insert
#print axioms BitplaneLaneVaryingReference.certOrbit_insert_of_laneVaryingReferenceEdge

end BitplaneLaneVaryingReference
