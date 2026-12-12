import L3ConcreteScanStreamAdapter
import L3EndpointAssembly
import L3Bucket31Coverage

namespace ToyScanBucket31StreamTest

open Finset E19Atomic E19AtomicMask E19Sat
open BiglineFamilyBasic SizeInterMaximality
open E19SIScanInsertionBridge E19ScanStreamAllBranches E19ScanStreamAlignedBridge
open PermutationAction PermutationNoOmission OrbitClosureAdapter
open L3ScanStreamAllStepAdapter L3ConcreteScanStreamAdapter QuickScanMaskCompletenessAdapter
open SizeInterMaskCompute L3EndpointAssembly
open L3Bucket31Coverage L3ColoringOrbitAdapter

def toy31RootRows : List Nat := []
def toy31ParentRows : List Nat := [31]
def toy31ChildA : List Nat := [31, 481]
def toy31ChildB : List Nat := [31, 992]
def toy31Catalog : List (List Nat) := [toy31RootRows, toy31ParentRows, toy31ChildA, toy31ChildB]
def toy31Perms : List Nat := [0xc5a928398a418820, 0xc5a928398a418801, 0xc5a928398a418041,
  0xc5a928398a400c41, 0xc5a928398a020c41, 0xc5a909398a418820,
  0xc5a909398a418801, 0xc5a909398a418041, 0xc5a909398a400c41,
  0xc5a909398a020c41, 0xc5a907498a418820, 0xc5a907498a418801,
  0xc5a907498a418041, 0xc5a907498a400c41, 0xc5a907498a020c41,
  0xc5a907324a418820, 0xc5a907324a418801, 0xc5a907324a418041,
  0xc5a907324a400c41, 0xc5a907324a020c41, 0xc5a9073152418820,
  0xc5a9073152418801, 0xc5a9073152418041, 0xc5a9073152400c41,
  0xc5a9073152020c41, 0xc5a149398a418820, 0xc5a149398a418801,
  0xc5a149398a418041, 0xc5a149398a400c41, 0xc5a149398a020c41,
  0xc5a147498a418820, 0xc5a147498a418801, 0xc5a147498a418041,
  0xc5a147498a400c41, 0xc5a147498a020c41, 0xc5a147324a418820,
  0xc5a147324a418801, 0xc5a147324a418041, 0xc5a147324a400c41,
  0xc5a147324a020c41, 0xc5a1473152418820, 0xc5a1473152418801,
  0xc5a1473152418041, 0xc5a1473152400c41, 0xc5a1473152020c41,
  0xc5a548398a418820, 0xc5a0ea498a418820, 0xc5a0ea498a418801,
  0xc5a0ea498a418041, 0xc5a0ea498a400c41, 0xc5a0ea498a020c41,
  0xc5a0ea324a418820, 0xc5a0ea324a418801, 0xc5a0ea324a418041,
  0xc5a0ea324a400c41, 0xc5a0ea324a020c41, 0xc5a0ea3152418820,
  0xc5a0ea3152418801, 0xc5a0ea3152418041, 0xc5a0ea3152400c41,
  0xc5a0ea3152020c41, 0xc5a50a398a418820, 0xc5a0e6524a418820,
  0xc5a0e6524a418801, 0xc5a0e6524a418041, 0xc5a0e6524a400c41,
  0xc5a0e6524a020c41, 0xc5a0e65152418820, 0xc5a0e65152418801,
  0xc5a0e65152418041, 0xc5a0e65152400c41, 0xc5a0e65152020c41,
  0xc5a507518a418820, 0xc5a0e62a92418820, 0xc5a0e62a92418801,
  0xc5a0e62a92418041, 0xc5a0e62a92400c41, 0xc5a0e62a92020c41,
  0xc5a507328a418820, 0xc5a5073154418820, 0xc42d49398a418820,
  0xc42d49398a418801, 0xc42d49398a418041, 0xc42d49398a400c41,
  0xc42d49398a020c41, 0xc42d47498a418820, 0xc42d47498a418801,
  0xc42d47498a418041, 0xc42d47498a400c41, 0xc42d47498a020c41,
  0xc42d47324a418820, 0xc42d47324a418801, 0xc42d47324a418041,
  0xc42d47324a400c41, 0xc42d47324a020c41, 0xc42d473152418820,
  0xc42d473152418801, 0xc42d473152418041, 0xc42d473152400c41,
  0xc42d473152020c41, 0xc4ad48398a418820, 0xc42cea498a418820,
  0xc42cea498a418801, 0xc42cea498a418041, 0xc42cea498a400c41,
  0xc42cea498a020c41, 0xc42cea324a418820, 0xc42cea324a418801,
  0xc42cea324a418041, 0xc42cea324a400c41, 0xc42cea324a020c41,
  0xc42cea3152418820, 0xc42cea3152418801, 0xc42cea3152418041,
  0xc42cea3152400c41, 0xc42cea3152020c41, 0xc4ad0a398a418820,
  0xc42ce6524a418820, 0xc42ce6524a418801, 0xc42ce6524a418041,
  0xc42ce6524a400c41, 0xc42ce6524a020c41, 0xc42ce65152418820,
  0xc42ce65152418801, 0xc42ce65152418041, 0xc42ce65152400c41,
  0xc42ce65152020c41, 0xc4ad07518a418820, 0xc42ce62a92418820,
  0xc42ce62a92418801, 0xc42ce62a92418041, 0xc42ce62a92400c41,
  0xc42ce62a92020c41, 0xc4ad07328a418820, 0xc4ad073154418820,
  0xc41d6a498a418820, 0xc41d6a498a418801, 0xc41d6a498a418041,
  0xc41d6a498a400c41, 0xc41d6a498a020c41, 0xc41d6a324a418820,
  0xc41d6a324a418801, 0xc41d6a324a418041, 0xc41d6a324a400c41,
  0xc41d6a324a020c41, 0xc41d6a3152418820, 0xc41d6a3152418801,
  0xc41d6a3152418041, 0xc41d6a3152400c41, 0xc41d6a3152020c41,
  0xc4a16a398a418820, 0xc41d66524a418820, 0xc41d66524a418801,
  0xc41d66524a418041, 0xc41d66524a400c41, 0xc41d66524a020c41,
  0xc41d665152418820, 0xc41d665152418801, 0xc41d665152418041,
  0xc41d665152400c41, 0xc41d665152020c41, 0xc4a167518a418820,
  0xc41d662a92418820, 0xc41d662a92418801, 0xc41d662a92418041,
  0xc41d662a92400c41, 0xc41d662a92020c41, 0xc4a167328a418820,
  0xc4a1673154418820, 0xc41ccb524a418820, 0xc41ccb524a418801,
  0xc41ccb524a418041, 0xc41ccb524a400c41, 0xc41ccb524a020c41,
  0xc41ccb5152418820, 0xc41ccb5152418801, 0xc41ccb5152418041,
  0xc41ccb5152400c41, 0xc41ccb5152020c41, 0xc4a0eb518a418820,
  0xc41ccb2a92418820, 0xc41ccb2a92418801, 0xc41ccb2a92418041,
  0xc41ccb2a92400c41, 0xc41ccb2a92020c41, 0xc4a0eb328a418820,
  0xc4a0eb3154418820, 0xc41cc55a92418820, 0xc41cc55a92418801,
  0xc41cc55a92418041, 0xc41cc55a92400c41, 0xc41cc55a92020c41,
  0xc4a0e65a8a418820, 0xc4a0e65954418820, 0xc4a0e62ad4418820,
  0x862d49398a418820, 0x862d49398a418801, 0x862d49398a418041,
  0x862d49398a400c41, 0x862d49398a020c41, 0x862d47498a418820,
  0x862d47498a418801, 0x862d47498a418041, 0x862d47498a400c41,
  0x862d47498a020c41, 0x862d47324a418820, 0x862d47324a418801,
  0x862d47324a418041, 0x862d47324a400c41, 0x862d47324a020c41,
  0x862d473152418820, 0x862d473152418801, 0x862d473152418041,
  0x862d473152400c41, 0x862d473152020c41, 0x962d48398a418820,
  0x862cea498a418820, 0x862cea498a418801, 0x862cea498a418041,
  0x862cea498a400c41, 0x862cea498a020c41, 0x862cea324a418820,
  0x862cea324a418801, 0x862cea324a418041, 0x862cea324a400c41,
  0x862cea324a020c41, 0x862cea3152418820, 0x862cea3152418801,
  0x862cea3152418041, 0x862cea3152400c41, 0x862cea3152020c41,
  0x962d0a398a418820, 0x862ce6524a418820, 0x862ce6524a418801,
  0x862ce6524a418041, 0x862ce6524a400c41, 0x862ce6524a020c41,
  0x862ce65152418820, 0x862ce65152418801, 0x862ce65152418041,
  0x862ce65152400c41, 0x862ce65152020c41, 0x962d07518a418820,
  0x862ce62a92418820, 0x862ce62a92418801, 0x862ce62a92418041,
  0x862ce62a92400c41, 0x862ce62a92020c41, 0x962d07328a418820,
  0x962d073154418820, 0x861d6a498a418820, 0x861d6a498a418801,
  0x861d6a498a418041, 0x861d6a498a400c41, 0x861d6a498a020c41,
  0x861d6a324a418820, 0x861d6a324a418801, 0x861d6a324a418041,
  0x861d6a324a400c41, 0x861d6a324a020c41, 0x861d6a3152418820,
  0x861d6a3152418801, 0x861d6a3152418041, 0x861d6a3152400c41,
  0x861d6a3152020c41, 0x96216a398a418820, 0x861d66524a418820,
  0x861d66524a418801, 0x861d66524a418041, 0x861d66524a400c41,
  0x861d66524a020c41, 0x861d665152418820, 0x861d665152418801,
  0x861d665152418041, 0x861d665152400c41, 0x861d665152020c41,
  0x962167518a418820, 0x861d662a92418820, 0x861d662a92418801,
  0x861d662a92418041, 0x861d662a92400c41, 0x861d662a92020c41,
  0x962167328a418820, 0x9621673154418820, 0x861ccb524a418820,
  0x861ccb524a418801, 0x861ccb524a418041, 0x861ccb524a400c41,
  0x861ccb524a020c41, 0x861ccb5152418820, 0x861ccb5152418801,
  0x861ccb5152418041, 0x861ccb5152400c41, 0x861ccb5152020c41,
  0x9620eb518a418820, 0x861ccb2a92418820, 0x861ccb2a92418801,
  0x861ccb2a92418041, 0x861ccb2a92400c41, 0x861ccb2a92020c41,
  0x9620eb328a418820, 0x9620eb3154418820, 0x861cc55a92418820,
  0x861cc55a92418801, 0x861cc55a92418041, 0x861cc55a92400c41,
  0x861cc55a92020c41, 0x9620e65a8a418820, 0x9620e65954418820,
  0x9620e62ad4418820, 0x83b16a498a418820, 0x83b16a498a418801,
  0x83b16a498a418041, 0x83b16a498a400c41, 0x83b16a498a020c41,
  0x83b16a324a418820, 0x83b16a324a418801, 0x83b16a324a418041,
  0x83b16a324a400c41, 0x83b16a324a020c41, 0x83b16a3152418820,
  0x83b16a3152418801, 0x83b16a3152418041, 0x83b16a3152400c41,
  0x83b16a3152020c41, 0x94316a398a418820, 0x83b166524a418820,
  0x83b166524a418801, 0x83b166524a418041, 0x83b166524a400c41,
  0x83b166524a020c41, 0x83b1665152418820, 0x83b1665152418801,
  0x83b1665152418041, 0x83b1665152400c41, 0x83b1665152020c41,
  0x943167518a418820, 0x83b1662a92418820, 0x83b1662a92418801,
  0x83b1662a92418041, 0x83b1662a92400c41, 0x83b1662a92020c41,
  0x943167328a418820, 0x9431673154418820, 0x83b0cb524a418820,
  0x83b0cb524a418801, 0x83b0cb524a418041, 0x83b0cb524a400c41,
  0x83b0cb524a020c41, 0x83b0cb5152418820, 0x83b0cb5152418801,
  0x83b0cb5152418041, 0x83b0cb5152400c41, 0x83b0cb5152020c41,
  0x9430eb518a418820, 0x83b0cb2a92418820, 0x83b0cb2a92418801,
  0x83b0cb2a92418041, 0x83b0cb2a92400c41, 0x83b0cb2a92020c41,
  0x9430eb328a418820, 0x9430eb3154418820, 0x83b0c55a92418820,
  0x83b0c55a92418801, 0x83b0c55a92418041, 0x83b0c55a92400c41,
  0x83b0c55a92020c41, 0x9430e65a8a418820, 0x9430e65954418820,
  0x9430e62ad4418820, 0x83998b524a418820, 0x83998b524a418801,
  0x83998b524a418041, 0x83998b524a400c41, 0x83998b524a020c41,
  0x83998b5152418820, 0x83998b5152418801, 0x83998b5152418041,
  0x83998b5152400c41, 0x83998b5152020c41, 0x941d8b518a418820,
  0x83998b2a92418820, 0x83998b2a92418801, 0x83998b2a92418041,
  0x83998b2a92400c41, 0x83998b2a92020c41, 0x941d8b328a418820,
  0x941d8b3154418820, 0x8399855a92418820, 0x8399855a92418801,
  0x8399855a92418041, 0x8399855a92400c41, 0x8399855a92020c41,
  0x941d865a8a418820, 0x941d865954418820, 0x941d862ad4418820,
  0x8398ac5a92418820, 0x8398ac5a92418801, 0x8398ac5a92418041,
  0x8398ac5a92400c41, 0x8398ac5a92020c41, 0x941ccc5a8a418820,
  0x941ccc5954418820, 0x941ccc2ad4418820, 0x941cc562d4418820]
def toy31Witnesses : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11,
  12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
  24, 0, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34,
  35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
  47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58,
  59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70,
  71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82,
  83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94,
  95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106,
  107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118,
  119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130,
  131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142,
  143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154,
  155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166,
  167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178,
  179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190,
  191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202,
  203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214,
  215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226,
  227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238,
  239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250,
  251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262,
  263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274,
  275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286,
  287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298,
  299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310,
  311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322,
  323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334,
  335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346,
  347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358,
  359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370,
  371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382,
  383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394,
  395, 396, 397, 398, 399, 400, 401, 402, 403, 404]
def toy31Nodes : List (List Nat × List Nat) := [(toy31ParentRows, toy31Witnesses)]

theorem toy31Perms_ok : toy31Perms.all (permOK 13) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem toy31Nodes_sat :
    satOKScanStreamRowsAll (candCost (candList []))
      toy31Perms (memRowsCatalog toy31Catalog) quickScanMask toy31Nodes = true := by
  decide +kernel

#print axioms toy31Nodes_sat

theorem toy31Parents_bucket31 :
    ∀ R ∈ catalogFamilies toy31Catalog, bucketCode R = 31 →
      ∃ bs ws, (bs, ws) ∈ toy31Nodes ∧ bs.toFinset.image (decode 13) = R := by
  intro R hR hcode
  simp [catalogFamilies, toy31Catalog] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · have h0 : bucketCode (toy31RootRows.toFinset.image (decode 13)) = 0 := by
      decide +kernel
    rw [h0] at hcode
    omega
  · exact ⟨toy31ParentRows, toy31Witnesses, by simp [toy31Nodes], rfl⟩
  · have h512 : bucketCode (toy31ChildA.toFinset.image (decode 13)) = 512 := by
      decide +kernel
    rw [h512] at hcode
    omega
  · have h1023 : bucketCode (toy31ChildB.toFinset.image (decode 13)) = 1023 := by
      decide +kernel
    rw [h1023] at hcode
    omega

theorem toy31ScanStep_bucket31 :
    ∀ R x, R ∈ catalogFamilies toy31Catalog → bucketCode R = 31 → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit (fun Q => Q ∈ catalogFamilies toy31Catalog) (insert x R) :=
  scanStep_of_scanStreamRowsAll_quickScanMask_on
    (fun R => bucketCode R = 31) toy31Nodes_sat toy31Perms_ok toy31Parents_bucket31

#print axioms toy31ScanStep_bucket31

theorem toy31Parent_mem_catalog :
    toy31ParentRows.toFinset.image (decode 13) ∈ catalogFamilies toy31Catalog := by
  simp [catalogFamilies, toy31Catalog]

theorem toy31Coverage_bucket31 :
    ∀ F : Finset (Finset (Fin 13)), ValidBigline F → bucketCode F = 31 →
      CertOrbit (fun Q => Q ∈ catalogFamilies toy31Catalog) F := by
  intro F hv hb
  have hu := bucket31_family_unique F hv hb
  rw [hu, bucket31Family_eq_parentRow31]
  exact certOrbit_self (fun Q => Q ∈ catalogFamilies toy31Catalog) toy31Parent_mem_catalog

theorem toy31ScanStep_orbit_bucket31 :
    ∀ F x, CertOrbit (fun Q => Q ∈ catalogFamilies toy31Catalog) F → x ∉ F →
      ValidBigline (insert x F) → MaximalSI (insert x F) x → bucketCode F = 31 →
      CertOrbit (fun Q => Q ∈ catalogFamilies toy31Catalog) (insert x F) := by
  intro F x hcF hxnot hv hmax hb
  have hvF0 : ValidBigline ((insert x F).erase x) := validBigline_erase (insert x F) x hv
  have herase : (insert x F).erase x = F := Finset.erase_insert hxnot
  have hvF : ValidBigline F := by
    rwa [herase] at hvF0
  have hu := bucket31_family_unique F hvF hb
  have hmem : F ∈ catalogFamilies toy31Catalog := by
    rw [hu, bucket31Family_eq_parentRow31]
    exact toy31Parent_mem_catalog
  exact toy31ScanStep_bucket31 F x hmem hb hxnot hv hmax

#print axioms toy31Coverage_bucket31
#print axioms toy31ScanStep_orbit_bucket31


theorem toy31Root_mem_catalog :
    (∅ : Finset (Finset (Fin 13))) ∈ catalogFamilies toy31Catalog := by
  simp [catalogFamilies, toy31Catalog, toy31RootRows]

theorem toy31Catalog_valid :
    ∀ R ∈ catalogFamilies toy31Catalog, ValidBigline R := by
  intro R hR
  simp [catalogFamilies, toy31Catalog] at hR
  rcases hR with rfl | rfl | rfl | rfl
  all_goals
    apply MaskValidReflect.validBigline_of_validBlocksBits
    decide +kernel

theorem toy31Catalog_coloring :
    ∀ R ∈ catalogFamilies toy31Catalog, 6 ≤ R.card → R.card ≤ 11 →
      (R.biUnion id).card = 12 → ProperColoring13 R := by
  intro R hR h6 h11 hsupport
  simp [catalogFamilies, toy31Catalog] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exfalso
    have hcard : (toy31RootRows.toFinset.image (decode 13)).card = 0 := by
      decide +kernel
    omega
  · exfalso
    have hcard : (toy31ParentRows.toFinset.image (decode 13)).card = 1 := by
      decide +kernel
    omega
  · exfalso
    have hcard : (toy31ChildA.toFinset.image (decode 13)).card = 2 := by
      decide +kernel
    omega
  · exfalso
    have hcard : (toy31ChildB.toFinset.image (decode 13)).card = 2 := by
      decide +kernel
    omega

theorem toy31LeafEndpoint : LeafEndpoint 31 32 :=
  leafEndpoint_of_bucketWitnesses 31 32 (catalogFamilies toy31Catalog)
    toy31Root_mem_catalog
    toy31Catalog_valid
    (fun F x hcF hxnot hv hmax hlo hhi =>
      toy31ScanStep_orbit_bucket31 F x hcF hxnot hv hmax (by omega))
    (fun F hv hlo hhi =>
      toy31Coverage_bucket31 F hv (by omega))
    toy31Catalog_coloring

#print axioms toy31LeafEndpoint

end ToyScanBucket31StreamTest
