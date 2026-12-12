import BitplaneBucket31Semantic
import B31PlanePositiveCompleteness
import B31RawPlane512
import SizeInterScanSemantics
import MaskValidReflect
import L3EndpointAssembly
import L3ColoringOrbitAdapter
import Mathlib.Data.List.GetD

namespace B31PlaneAssembly

open Finset E19Atomic E19AtomicMask
open L3Bucket31Coverage BitplaneBucket31Compute BitplaneBucket31Semantic
open SizeInterScanSemantics B31PositiveCompleteness B31RawPlane512
open BiglineFamilyBasic SizeInterMaximality PermutationNoOmission L3EndpointAssembly L3ColoringOrbitAdapter
open BitplaneCount4 BitplaneLaneGeometry

theorem valid_b31Fam : ValidBigline b31Fam := by
  change ValidBigline (([31] : List Nat).toFinset.image (decode 13))
  exact MaskValidReflect.validBigline_of_validBlocksBits (by decide +kernel : MaskValidReflect.validBlocksBits [31] = true)

#print axioms valid_b31Fam

theorem bucket31Line_eq_decode31 : bucket31Line = decode 13 31 := by
  decide +kernel

theorem positive_mask_mem_of_scanInsertionOK {x : Finset (Fin 13)}
    (hscan : ScanInsertionOK b31Fam x) :
    encode x ∈ b31PositiveMasks := by
  have hpmem : bucket31Line ∈ b31Fam := by simp [b31Fam]
  have hle : bucket31Line.card ≤ x.card := hscan.sizeMax bucket31Line hpmem
  have hpcard : bucket31Line.card = 5 := by decide +kernel
  have hxle : x.card ≤ 5 := hscan.sizeOk.2
  have hcard : x.card = 5 := by omega
  have hinter0 : (x ∩ bucket31Line).card ≤ 1 := hscan.pairLegal bucket31Line hpmem
  rw [bucket31Line_eq_decode31] at hinter0
  exact b31_positive_mask_mem_of_card_inter x hcard hinter0

#print axioms positive_mask_mem_of_scanInsertionOK

def b31LaneExtractionMasks : List Nat :=
  (List.range 406).map fun lane => extractMask13 candPlanes lane

theorem b31LaneExtractionMasks_correct :
    b31LaneExtractionMasks = b31PositiveMasks := by
  decide +kernel

#print axioms b31LaneExtractionMasks_correct

theorem activeMask_eq_low406 : activeMask = 2 ^ 406 - 1 := by
  decide +kernel

theorem laneBit_activeMask_of_lt406 {lane : Nat} (hl : lane < 406) :
    laneBit activeMask lane = true := by
  unfold laneBit
  rw [activeMask_eq_low406, Nat.testBit_two_pow_sub_one]
  simp [hl]

theorem planeCheck_lane_true_of_lt406 {lane : Nat} (hl : lane < 406) :
    laneBit (b31PlaneCheck 512 activeMask candPlanes permDigitPlanes childBPlane) lane = true := by
  rw [check_sat]
  exact laneBit_activeMask_of_lt406 hl

#print axioms planeCheck_lane_true_of_lt406

def b31PlaneChildA : Finset (Finset (Fin 13)) :=
  (([31, 481] : List Nat).map fun m => decode 13 m).toFinset

def b31PlaneChildB : Finset (Finset (Fin 13)) :=
  (([31, 992] : List Nat).map fun m => decode 13 m).toFinset

def b31PlaneCatalog : Finset (Finset (Finset (Fin 13))) :=
  {(∅ : Finset (Finset (Fin 13))), b31Fam, b31PlaneChildA, b31PlaneChildB}

def b31PlaneCertified (F : Finset (Finset (Fin 13))) : Prop :=
  F ∈ b31PlaneCatalog

theorem b31PlaneCertified_childA : b31PlaneCertified b31PlaneChildA := by
  simp [b31PlaneCertified, b31PlaneCatalog]

theorem b31PlaneCertified_childB : b31PlaneCertified b31PlaneChildB := by
  simp [b31PlaneCertified, b31PlaneCatalog]

theorem permDigitPlanes_length : permDigitPlanes.length = 13 := by
  rfl

theorem extraction_lane_eq_of_positive_mem {x : Finset (Fin 13)}
    (hmem : encode x ∈ b31PositiveMasks) :
    ∃ lane < 406, extractMask13 candPlanes lane = encode x := by
  rcases (List.mem_iff_getElem).mp hmem with ⟨i, hi, hix⟩
  have hlen : b31PositiveMasks.length = 406 := by decide +kernel
  have hi406 : i < 406 := by omega
  refine ⟨i, hi406, ?_⟩
  have hcongr := congrArg (fun l => l.getD i 0) b31LaneExtractionMasks_correct
  have hleft : b31LaneExtractionMasks.getD i 0 = extractMask13 candPlanes i := by
    simp [b31LaneExtractionMasks, hi406]
  have hright : b31PositiveMasks.getD i 0 = encode x := by
    rw [List.getD_eq_getElem _ _ hi]
    exact hix
  rw [hleft, hright] at hcongr
  exact hcongr

theorem laneLine_cand_eq_of_extraction {x : Finset (Fin 13)} {lane : Nat}
    (hex : extractMask13 candPlanes lane = encode x) :
    laneLine candPlanes lane = x := by
  rw [laneLine_eq_decode_extractMask13, hex, decode_encode]

#print axioms laneLine_cand_eq_of_extraction

theorem b31Plane_scanStep_bucket31 (x : Finset (Fin 13))
    (hxnot : x ∉ b31Fam)
    (hvalid : ValidBigline (insert x b31Fam))
    (hmax : MaximalSI (insert x b31Fam) x) :
    CertOrbit b31PlaneCertified (insert x b31Fam) := by
  have hscan0 := scanInsertionOK_of_valid_and_maximal valid_b31Fam hxnot hvalid hmax
  have hmem := positive_mask_mem_of_scanInsertionOK hscan0
  rcases extraction_lane_eq_of_positive_mem hmem with ⟨lane, hlane, hextract⟩
  have hcheck := planeCheck_lane_true_of_lt406 hlane
  have hcert := scan_and_certOrbit_insert_of_b31PlaneCheck_lane
    b31PlaneCertified (width := 512) (lane := lane) (by omega : lane < 512)
    activeMask candPlanes permDigitPlanes childBPlane
    permDigitPlanes_length b31PlaneCertified_childA b31PlaneCertified_childB hcheck
  have hxline : laneLine candPlanes lane = x := laneLine_cand_eq_of_extraction hextract
  rw [hxline] at hcert
  exact hcert.2

#print axioms b31Plane_scanStep_bucket31


theorem valid_b31PlaneChildA : ValidBigline b31PlaneChildA := by
  change ValidBigline (([31, 481] : List Nat).toFinset.image (decode 13))
  exact MaskValidReflect.validBigline_of_validBlocksBits
    (by decide +kernel : MaskValidReflect.validBlocksBits [31, 481] = true)

theorem valid_b31PlaneChildB : ValidBigline b31PlaneChildB := by
  change ValidBigline (([31, 992] : List Nat).toFinset.image (decode 13))
  exact MaskValidReflect.validBigline_of_validBlocksBits
    (by decide +kernel : MaskValidReflect.validBlocksBits [31, 992] = true)

theorem valid_emptyFam13 : ValidBigline (∅ : Finset (Finset (Fin 13))) := by
  constructor
  · intro a ha
    simp at ha
  constructor
  · intro a ha
    simp at ha
  · simp [familyCost]

theorem b31PlaneCatalog_valid :
    ∀ R ∈ b31PlaneCatalog, ValidBigline R := by
  intro R hR
  simp [b31PlaneCatalog] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exact valid_emptyFam13
  · exact valid_b31Fam
  · exact valid_b31PlaneChildA
  · exact valid_b31PlaneChildB

#print axioms b31PlaneCatalog_valid

theorem bucket31Family_eq_b31Fam : bucket31Family = b31Fam := rfl

theorem b31Plane_scanStep_orbit_bucket31 (F : Finset (Finset (Fin 13))) (x : Finset (Fin 13))
    (hcF : CertOrbit b31PlaneCertified F)
    (hxnot : x ∉ F)
    (hvalid : ValidBigline (insert x F))
    (hmax : MaximalSI (insert x F) x)
    (hlo : 31 ≤ bucketCode F) (hhi : bucketCode F < 32) :
    CertOrbit b31PlaneCertified (insert x F) := by
  have hb : bucketCode F = 31 := by omega
  have hvF0 : ValidBigline ((insert x F).erase x) := validBigline_erase (insert x F) x hvalid
  have herase : (insert x F).erase x = F := Finset.erase_insert hxnot
  have hvF : ValidBigline F := by
    rwa [herase] at hvF0
  have hu := bucket31_family_unique F hvF hb
  rw [hu, bucket31Family_eq_b31Fam] at hxnot hvalid hmax ⊢
  exact b31Plane_scanStep_bucket31 x hxnot hvalid hmax

#print axioms b31Plane_scanStep_orbit_bucket31

theorem b31PlaneCoverage_bucket31 (F : Finset (Finset (Fin 13)))
    (hvalid : ValidBigline F)
    (hlo : 31 ≤ bucketCode F) (hhi : bucketCode F < 32) :
    CertOrbit b31PlaneCertified F := by
  have hb : bucketCode F = 31 := by omega
  have hu := bucket31_family_unique F hvalid hb
  rw [hu, bucket31Family_eq_b31Fam]
  exact certOrbit_self b31PlaneCertified (by
    simp [b31PlaneCertified, b31PlaneCatalog])

#print axioms b31PlaneCoverage_bucket31

theorem b31PlaneCatalog_coloring :
    ∀ R ∈ b31PlaneCatalog, 6 ≤ R.card → R.card ≤ 11 →
      (R.biUnion id).card = 12 → ProperColoring13 R := by
  intro R hR h6 h11 hsupport
  simp [b31PlaneCatalog] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exfalso
    have hcard : (∅ : Finset (Finset (Fin 13))).card = 0 := by simp
    omega
  · exfalso
    have hcard : b31Fam.card = 1 := by rfl
    omega
  · exfalso
    have hcard : b31PlaneChildA.card = 2 := by decide +kernel
    omega
  · exfalso
    have hcard : b31PlaneChildB.card = 2 := by decide +kernel
    omega

#print axioms b31PlaneCatalog_coloring

theorem b31PlaneLeafEndpoint : LeafEndpoint 31 32 :=
  leafEndpoint_of_bucketWitnesses 31 32 b31PlaneCatalog
    (by simp [b31PlaneCatalog])
    b31PlaneCatalog_valid
    (fun F x hcF hxnot hv hmax hlo hhi =>
      b31Plane_scanStep_orbit_bucket31 F x hcF hxnot hv hmax hlo hhi)
    (fun F hv hlo hhi => b31PlaneCoverage_bucket31 F hv hlo hhi)
    b31PlaneCatalog_coloring

#print axioms b31PlaneLeafEndpoint

end B31PlaneAssembly
