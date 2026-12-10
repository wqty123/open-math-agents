
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Order8BitDFS

def candEdges : List Nat := [1, 2053, 1054733, 7354397, 2107413, 4105, 4206617, 8209, 2, 16390, 1097742, 7454750, 2179094, 32778, 4292634, 65554, 4, 1048588, 7340060, 2097172, 8, 4194328, 16, 32, 16544, 1098144, 7455648, 2179744, 33056, 4293408, 66080, 64, 131264, 1442240, 8258496, 2753216, 262464, 4981568, 524864, 128, 1048960, 7340928, 2097792, 256, 4195072, 512, 1024, 134144, 1448960, 8272896, 2763776, 267264, 4994048, 533504, 2048, 1054720, 7354368, 2107392, 4096, 4206592, 8192, 16384, 1097728, 7454720, 2179072, 32768, 4292608, 65536, 131072, 1441792, 8257536, 2752512, 262144, 4980736, 524288, 1048576, 7340032, 2097152, 4194304]
def candIncAdd : List Nat := [257, 1048833, 17826049, 286261505, 269484289, 16777473, 285212929, 268435713, 4097, 1052673, 17829889, 286265345, 269488129, 16781313, 285216769, 268439553, 1048577, 17825793, 286261249, 269484033, 16777217, 285212673, 268435457, 4112, 1052688, 17829904, 286265360, 269488144, 16781328, 285216784, 268439568, 65552, 1114128, 17891344, 286326800, 269549584, 16842768, 285278224, 268501008, 1048592, 17825808, 286261264, 269484048, 16777232, 285212688, 268435472, 65792, 1114368, 17891584, 286327040, 269549824, 16843008, 285278464, 268501248, 1048832, 17826048, 286261504, 269484288, 16777472, 285212928, 268435712, 1052672, 17829888, 286265344, 269488128, 16781312, 285216768, 268439552, 1114112, 17891328, 286326784, 269549568, 16842752, 285278208, 268500992, 17825792, 286261248, 269484032, 285212672]
def candForbid : List Nat := [255, 272327039968550655, 115122661854895157509887, 580369156088790326968063, 230245051382750346469119, 980377343886781695, 388499941131442179734783, 1960754687773563135, 65280, 34587645138458115870, 115253060063669417672574, 580554458806522170310654, 230471532482200377229278, 124515522498449047404, 388705833040033116782588, 249031044996898029528, 990750, 115121627012143280782974, 580367685522774502145790, 230243254024286560575198, 3566700, 388498307169202374376700, 7133400, 2139095040, 34587653451106229760, 115253060095251390561804, 580554458851400286666332, 230471532537051674893848, 124515552418420780032, 388705833089897706355784, 249031104834702465024, 547608330240, 4427220697546814914560, 131945065661262100565004, 604274677286920252185692, 259462910624977386215448, 15937994509744752033792, 415061631351590597445704, 31875989018941895737344, 8311013376000, 115121627043725127846924, 580367685567653969026140, 230243254079139242317848, 29919648153600, 388498307219068448688200, 59839296307200, 17944029765304320, 4427506737762124431390, 131946101527931076873342, 604276136479034537041150, 259464696318100029315294, 15938977601466258161772, 415063252809076707707132, 31877937258902751019224, 272327039967559710, 115122661854895153745022, 580369156088790321618174, 230245051382750339930334, 980377343883214956, 388499941131442173790460, 1960754687766429912, 34587645138457075200, 115253060063669413903884, 580554458806522165001820, 230471532482200370732568, 124515522498445470720, 388705833040033110883400, 249031044996890941440, 4427220688817042227200, 131945065629648037481484, 604274677242386524822620, 259462910570479032735768, 15937994479741352017920, 415061631302104621795400, 31875988959482704035840, 115121627012143277018124, 580367685522774496795740, 230243254024286554036248, 388498307169202368432200]
def edgeCands : List Nat := [255, 65280, 990750, 3566700, 7133400, 2139095040, 547608330240, 8311013376000, 29919648153600, 59839296307200, 17944029765304320, 272327039967559710, 980377343883214956, 1960754687766429912, 34587645138457075200, 124515522498445470720, 249031044996890941440, 4427220688817042227200, 15937994479741352017920, 31875988959482704035840, 115121627012143277018124, 230243254024286554036248, 388498307169202368432200]

def allCand : Nat := 604462909807314587353087
def fullEdges : Nat := 8388607

def nib (x v : Nat) : Nat := (x >>> (4*v)) &&& 15

def costNib (x : Nat) : Nat := if x ≤ 3 then 2 else if x = 4 then 5 else 9

def lcost (inc : Nat) : Nat :=
  costNib (nib inc 0) + costNib (nib inc 1) + costNib (nib inc 2) + costNib (nib inc 3) +
  costNib (nib inc 4) + costNib (nib inc 5) + costNib (nib inc 6) + costNib (nib inc 7)

def incOk (inc : Nat) : Bool :=
  nib inc 0 ≤ 5 && nib inc 1 ≤ 5 && nib inc 2 ≤ 5 && nib inc 3 ≤ 5 &&
  nib inc 4 ≤ 5 && nib inc 5 ≤ 5 && nib inc 6 ≤ 5 && nib inc 7 ≤ 5

def deficit (x : Nat) : Nat := if x < 3 then 3 - x else 0

def lsup (q inc : Nat) : Nat :=
  q + deficit (nib inc 0) + deficit (nib inc 1) + deficit (nib inc 2) + deficit (nib inc 3) +
  deficit (nib inc 4) + deficit (nib inc 5) + deficit (nib inc 6) + deficit (nib inc 7)


/-!
Standalone order-8 lowclique certificate prototype.

This file kernel-checks two finite layers:
1. the bounded integer enumeration of the 63 aggregate shape-count solutions;
2. the six shape-constrained exact-cover searches that have no solution.

The enumeration uses direct arithmetic elimination of `ab` and `aabbb`; the scan uses
precomputed candidate lists for the first uncovered edge.  No `sorry`, `native_decide`, or
extra axioms are used.
-/

def ctzStep : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel+1, x, acc =>
    if (x >>> acc) &&& 1 = 1 then acc else ctzStep fuel x (acc+1)

def ctz23 (x : Nat) : Nat := ctzStep 23 x 0

def candShapeAdd : List Nat := [1, 4096, 16777216, 4294967296, 16777216, 4096, 16777216, 4096, 1, 4096, 16777216, 4294967296, 16777216, 4096, 16777216, 4096, 16, 65536, 268435456, 65536, 16, 65536, 16, 1, 4096, 16777216, 4294967296, 16777216, 4096, 16777216, 4096, 1, 4096, 16777216, 4294967296, 16777216, 4096, 16777216, 4096, 16, 65536, 268435456, 65536, 16, 65536, 16, 1, 4096, 16777216, 4294967296, 16777216, 4096, 16777216, 4096, 16, 65536, 268435456, 65536, 16, 65536, 16, 16, 65536, 268435456, 65536, 16, 65536, 16, 16, 65536, 268435456, 65536, 16, 65536, 16, 256, 1048576, 256, 256]
def edgeCandLists : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6, 7],
  [8, 9, 10, 11, 12, 13, 14, 15],
  [1, 2, 3, 4, 9, 10, 11, 12, 16, 17, 18, 19],
  [2, 3, 5, 6, 10, 11, 13, 14, 17, 18, 20, 21],
  [3, 4, 6, 7, 11, 12, 14, 15, 18, 19, 21, 22],
  [23, 24, 25, 26, 27, 28, 29, 30],
  [31, 32, 33, 34, 35, 36, 37, 38],
  [24, 25, 26, 27, 32, 33, 34, 35, 39, 40, 41, 42],
  [25, 26, 28, 29, 33, 34, 36, 37, 40, 41, 43, 44],
  [26, 27, 29, 30, 34, 35, 37, 38, 41, 42, 44, 45],
  [46, 47, 48, 49, 50, 51, 52, 53],
  [1, 2, 3, 4, 47, 48, 49, 50, 54, 55, 56, 57],
  [2, 3, 5, 6, 48, 49, 51, 52, 55, 56, 58, 59],
  [3, 4, 6, 7, 49, 50, 52, 53, 56, 57, 59, 60],
  [9, 10, 11, 12, 24, 25, 26, 27, 61, 62, 63, 64],
  [10, 11, 13, 14, 25, 26, 28, 29, 62, 63, 65, 66],
  [11, 12, 14, 15, 26, 27, 29, 30, 63, 64, 66, 67],
  [32, 33, 34, 35, 47, 48, 49, 50, 68, 69, 70, 71],
  [33, 34, 36, 37, 48, 49, 51, 52, 69, 70, 72, 73],
  [34, 35, 37, 38, 49, 50, 52, 53, 70, 71, 73, 74],
  [2, 3, 10, 11, 17, 18, 25, 26, 33, 34, 40, 41, 48, 49, 55, 56, 62, 63, 69, 70, 75, 76],
  [3, 4, 11, 12, 18, 19, 26, 27, 34, 35, 41, 42, 49, 50, 56, 57, 63, 64, 70, 71, 76, 77],
  [3, 6, 11, 14, 18, 21, 26, 29, 34, 37, 41, 44, 49, 52, 56, 59, 63, 66, 70, 73, 76, 78]]


/-- Vertex masks of the 79 candidate cliques, in the same row order as `candEdges`. -/
def candVertices : List Nat := [5, 37, 101, 229, 165, 69, 197, 133, 9, 41, 105, 233, 169, 73, 201, 137, 33, 97, 225, 161, 65, 193, 129, 10, 42, 106, 234, 170, 74, 202, 138, 18, 50, 114, 242, 178, 82, 210, 146, 34, 98, 226, 162, 66, 194, 130, 20, 52, 116, 244, 180, 84, 212, 148, 36, 100, 228, 164, 68, 196, 132, 40, 104, 232, 168, 72, 200, 136, 48, 112, 240, 176, 80, 208, 144, 96, 224, 160, 192]
def adjMasks : List Nat := [236, 248, 241, 227, 230, 223, 191, 127]
def edgeEndpoints : List (Nat × Nat) := [(0, 2), (0, 3), (0, 5), (0, 6), (0, 7), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (2, 4), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]

/-- The intended graph is the join of the 5-cycle `0-2-4-1-3-0` on vertices `0..4`
with the clique `5,6,7`. -/
def expectedAdjacent (a b : Nat) : Bool :=
  if a == b then false
  else if a < 5 && b < 5 then
    (a == 0 && b == 2) || (a == 2 && b == 0) ||
    (a == 0 && b == 3) || (a == 3 && b == 0) ||
    (a == 1 && b == 3) || (a == 3 && b == 1) ||
    (a == 1 && b == 4) || (a == 4 && b == 1) ||
    (a == 2 && b == 4) || (a == 4 && b == 2)
  else true

set_option maxRecDepth 1000000 in
theorem adjacency_table_is_C5_join_K3 :
    (List.range 8).all (fun a =>
      (List.range 8).all (fun b =>
        Nat.testBit (adjMasks.getD a 0) b == expectedAdjacent a b)) = true := by
  decide +kernel



def bitNat (x i : Nat) : Bool := Nat.testBit x i

def popcount8 (vm : Nat) : Nat :=
  (if bitNat vm 0 then 1 else 0) + (if bitNat vm 1 then 1 else 0) +
  (if bitNat vm 2 then 1 else 0) + (if bitNat vm 3 then 1 else 0) +
  (if bitNat vm 4 then 1 else 0) + (if bitNat vm 5 then 1 else 0) +
  (if bitNat vm 6 then 1 else 0) + (if bitNat vm 7 then 1 else 0)

def isCliqueMask (vm : Nat) : Bool :=
  (List.range 8).all fun a =>
    (List.range 8).all fun b =>
      if a < b && bitNat vm a && bitNat vm b then
        Nat.testBit (adjMasks.getD a 0) b
      else true

def edgeMaskOf (vm : Nat) : Nat :=
  (edgeEndpoints.zip (List.range edgeEndpoints.length)).foldl (fun acc ep =>
    if bitNat vm ep.1.1 && bitNat vm ep.1.2 then acc + 2^ep.2 else acc) 0

def enumCliqueEdges : List Nat :=
  (List.range 256).filterMap fun vm =>
    let pc := popcount8 vm
    if 2 ≤ pc && pc ≤ 5 && isCliqueMask vm then some (edgeMaskOf vm) else none

def memNat (xs : List Nat) (a : Nat) : Bool := xs.any fun x => x == a

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !memNat xs x && nodupNat xs

def incAddOf (vm : Nat) : Nat :=
  (if bitNat vm 0 then 1 <<< (4*0) else 0) + (if bitNat vm 1 then 1 <<< (4*1) else 0) +
  (if bitNat vm 2 then 1 <<< (4*2) else 0) + (if bitNat vm 3 then 1 <<< (4*3) else 0) +
  (if bitNat vm 4 then 1 <<< (4*4) else 0) + (if bitNat vm 5 then 1 <<< (4*5) else 0) +
  (if bitNat vm 6 then 1 <<< (4*6) else 0) + (if bitNat vm 7 then 1 <<< (4*7) else 0)

def countARange (vm : Nat) : Nat :=
  (if bitNat vm 0 then 1 else 0) + (if bitNat vm 1 then 1 else 0) +
  (if bitNat vm 2 then 1 else 0) + (if bitNat vm 3 then 1 else 0) +
  (if bitNat vm 4 then 1 else 0)

def countBRange (vm : Nat) : Nat :=
  (if bitNat vm 5 then 1 else 0) + (if bitNat vm 6 then 1 else 0) +
  (if bitNat vm 7 then 1 else 0)

def shapeIndexOf (vm : Nat) : Nat :=
  let ca := countARange vm
  let cb := countBRange vm
  if ca == 2 && cb == 0 then 0 else
  if ca == 1 && cb == 1 then 1 else
  if ca == 0 && cb == 2 then 2 else
  if ca == 2 && cb == 1 then 3 else
  if ca == 1 && cb == 2 then 4 else
  if ca == 0 && cb == 3 then 5 else
  if ca == 2 && cb == 2 then 6 else
  if ca == 1 && cb == 3 then 7 else 8

def shapeAddOf (vm : Nat) : Nat := 1 <<< (4 * shapeIndexOf vm)


/-- Actual `(AA,BB,AB)` edge counts inside a candidate vertex mask. -/
def edgeTypeCounts (vm : Nat) : Nat × Nat × Nat :=
  (edgeEndpoints.zip (List.range edgeEndpoints.length)).foldl (fun acc ep =>
    if bitNat vm ep.1.1 && bitNat vm ep.1.2 then
      if ep.1.2 < 5 then (acc.1+1,acc.2.1,acc.2.2)
      else if 5 ≤ ep.1.1 then (acc.1,acc.2.1+1,acc.2.2)
      else (acc.1,acc.2.1,acc.2.2+1)
    else acc) (0,0,0)

/-- Expected `(AA,BB,AB)` edge counts of the nine aggregate shapes. -/
def expectedEdgeTypeCounts (shape : Nat) : Nat × Nat × Nat :=
  if shape == 0 then (1,0,0) else
  if shape == 1 then (0,0,1) else
  if shape == 2 then (0,1,0) else
  if shape == 3 then (1,0,2) else
  if shape == 4 then (0,1,2) else
  if shape == 5 then (0,3,0) else
  if shape == 6 then (1,1,4) else
  if shape == 7 then (0,3,3) else (1,3,6)

def candidateRowOk (i : Nat) : Bool :=
  let vm := candVertices.getD i 0
  edgeMaskOf vm == candEdges.getD i 0 &&
  incAddOf vm == candIncAdd.getD i 0 &&
  shapeAddOf vm == candShapeAdd.getD i 0 &&
  edgeTypeCounts vm == expectedEdgeTypeCounts (shapeIndexOf vm)

set_option maxRecDepth 1000000 in
theorem candidate_clique_table_valid :
    candVertices.length = 79 ∧ candEdges.length = 79 ∧
    (List.range 79).all candidateRowOk = true ∧
    enumCliqueEdges.length = 79 ∧
    nodupNat enumCliqueEdges = true ∧ nodupNat candEdges = true ∧
    enumCliqueEdges.all (fun x => memNat candEdges x) = true ∧
    candEdges.all (fun x => memNat enumCliqueEdges x) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem edge_candidate_lists_valid :
    edgeCandLists.length = 23 ∧
    edgeCandLists.all nodupNat = true ∧
    (List.range 23).all (fun e =>
      (List.range 79).all (fun ci =>
        memNat (edgeCandLists.getD e []) ci ==
          Nat.testBit (candEdges.getD ci 0) e)) = true := by
  decide +kernel

/-- Arithmetic case split behind the combined-incidence filter. -/
theorem high_incidence_cases (n4 n5 : Nat) (h : 16 + 3*n4 + 7*n5 ≤ 23) :
    (n4 = 0 ∧ n5 = 0) ∨ (n4 = 1 ∧ n5 = 0) ∨
    (n4 = 2 ∧ n5 = 0) ∨ (n4 = 0 ∧ n5 = 1) := by
  omega

namespace Aggregate

def range (n : Nat) : List Nat := List.range n

/-- Bounded enumeration of aggregate shape-count vectors.  The loops cover the immediate
linear bounds; `aabbb` is determined by the AA edge equation and `ab` by the AB edge equation. -/
def enumAggregates : List (List Nat) :=
  (range 6).flatMap fun aa =>
  (range 6).flatMap fun aab =>
  (range 4).flatMap fun aabb =>
  (range 4).flatMap fun bb =>
  (range 4).flatMap fun abb =>
  (range 2).flatMap fun bbb =>
  (range 2).flatMap fun abbb =>
    let s := aa + aab + aabb
    if s ≤ 5 then
      let aabbb := 5 - s
      let t := 2*aab + 2*abb + 4*aabb + 3*abbb + 6*aabbb
      if t ≤ 15 then
        let ab := 15 - t
        if bb + abb + 3*bbb + aabb + 3*abbb + 3*aabbb = 3 then
          [[aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb]]
        else []
      else []
    else []

def aggregateData : List (List Nat) := [
  [0, 1, 1, 3, 0, 0, 2, 0, 0],
  [0, 1, 0, 4, 0, 0, 0, 0, 1],
  [0, 1, 1, 4, 1, 0, 1, 0, 0],
  [0, 3, 2, 4, 0, 0, 1, 0, 0],
  [0, 2, 0, 5, 0, 0, 0, 1, 0],
  [0, 5, 0, 5, 0, 1, 0, 0, 0],
  [0, 1, 1, 5, 2, 0, 0, 0, 0],
  [0, 3, 2, 5, 1, 0, 0, 0, 0],
  [0, 5, 3, 5, 0, 0, 0, 0, 0],
  [1, 1, 0, 1, 0, 0, 3, 0, 0],
  [1, 1, 0, 2, 1, 0, 2, 0, 0],
  [1, 3, 1, 2, 0, 0, 2, 0, 0],
  [1, 3, 0, 3, 0, 0, 0, 0, 1],
  [1, 1, 0, 3, 2, 0, 1, 0, 0],
  [1, 3, 1, 3, 1, 0, 1, 0, 0],
  [1, 5, 2, 3, 0, 0, 1, 0, 0],
  [1, 4, 0, 4, 0, 0, 0, 1, 0],
  [1, 7, 0, 4, 0, 1, 0, 0, 0],
  [1, 1, 0, 4, 3, 0, 0, 0, 0],
  [1, 3, 1, 4, 2, 0, 0, 0, 0],
  [1, 5, 2, 4, 1, 0, 0, 0, 0],
  [1, 7, 3, 4, 0, 0, 0, 0, 0],
  [2, 3, 0, 0, 0, 0, 3, 0, 0],
  [2, 3, 0, 1, 1, 0, 2, 0, 0],
  [2, 5, 1, 1, 0, 0, 2, 0, 0],
  [2, 5, 0, 2, 0, 0, 0, 0, 1],
  [2, 3, 0, 2, 2, 0, 1, 0, 0],
  [2, 5, 1, 2, 1, 0, 1, 0, 0],
  [2, 7, 2, 2, 0, 0, 1, 0, 0],
  [2, 6, 0, 3, 0, 0, 0, 1, 0],
  [2, 9, 0, 3, 0, 1, 0, 0, 0],
  [2, 3, 0, 3, 3, 0, 0, 0, 0],
  [2, 5, 1, 3, 2, 0, 0, 0, 0],
  [2, 7, 2, 3, 1, 0, 0, 0, 0],
  [2, 9, 3, 3, 0, 0, 0, 0, 0],
  [3, 5, 0, 0, 1, 0, 2, 0, 0],
  [3, 7, 1, 0, 0, 0, 2, 0, 0],
  [3, 7, 0, 1, 0, 0, 0, 0, 1],
  [3, 5, 0, 1, 2, 0, 1, 0, 0],
  [3, 7, 1, 1, 1, 0, 1, 0, 0],
  [3, 9, 2, 1, 0, 0, 1, 0, 0],
  [3, 8, 0, 2, 0, 0, 0, 1, 0],
  [3, 11, 0, 2, 0, 1, 0, 0, 0],
  [3, 5, 0, 2, 3, 0, 0, 0, 0],
  [3, 7, 1, 2, 2, 0, 0, 0, 0],
  [3, 9, 2, 2, 1, 0, 0, 0, 0],
  [3, 11, 3, 2, 0, 0, 0, 0, 0],
  [4, 9, 0, 0, 0, 0, 0, 0, 1],
  [4, 7, 0, 0, 2, 0, 1, 0, 0],
  [4, 9, 1, 0, 1, 0, 1, 0, 0],
  [4, 11, 2, 0, 0, 0, 1, 0, 0],
  [4, 10, 0, 1, 0, 0, 0, 1, 0],
  [4, 13, 0, 1, 0, 1, 0, 0, 0],
  [4, 7, 0, 1, 3, 0, 0, 0, 0],
  [4, 9, 1, 1, 2, 0, 0, 0, 0],
  [4, 11, 2, 1, 1, 0, 0, 0, 0],
  [4, 13, 3, 1, 0, 0, 0, 0, 0],
  [5, 12, 0, 0, 0, 0, 0, 1, 0],
  [5, 15, 0, 0, 0, 1, 0, 0, 0],
  [5, 9, 0, 0, 3, 0, 0, 0, 0],
  [5, 11, 1, 0, 2, 0, 0, 0, 0],
  [5, 13, 2, 0, 1, 0, 0, 0, 0],
  [5, 15, 3, 0, 0, 0, 0, 0, 0]]

def validAggregate : List Nat → Bool
  | [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] =>
      aa + aab + aabb + aabbb = 5 &&
      bb + abb + 3*bbb + aabb + 3*abbb + 3*aabbb = 3 &&
      ab + 2*aab + 2*abb + 4*aabb + 3*abbb + 6*aabbb = 15
  | _ => false

/-- Simple bounds following immediately from the three linear edge-cover equations.
They justify exactly the bounded box and elimination used by `enumAggregates`. -/
theorem aggregate_bounds (aa ab bb aab abb bbb aabb abbb aabbb : Nat)
    (h1 : aa + aab + aabb + aabbb = 5)
    (h2 : bb + abb + 3*bbb + aabb + 3*abbb + 3*aabbb = 3)
    (h3 : ab + 2*aab + 2*abb + 4*aabb + 3*abbb + 6*aabbb = 15) :
    aa ≤ 5 ∧ ab ≤ 15 ∧ bb ≤ 3 ∧ aab ≤ 5 ∧ abb ≤ 3 ∧ bbb ≤ 1 ∧
      aabb ≤ 3 ∧ abbb ≤ 1 ∧ aabbb ≤ 1 := by
  omega

/-- Enumerate compositions of `total` into `parts` parts, each at most5. -/
def comps : Nat → Nat → List (List Nat)
  | 0, total => if total = 0 then [[]] else []
  | parts+1, total =>
      (range 6).flatMap fun x =>
        if x ≤ total then (comps parts (total-x)).map fun xs => x :: xs else []

def suml (xs : List Nat) : Nat := xs.foldl (·+·) 0

def costOf (x : Nat) : Nat := if x ≤ 3 then 2 else if x = 4 then 5 else 9

def incCost (xs : List Nat) : Nat := suml (xs.map costOf)

def incDeficit (x : Nat) : Nat := if x < 3 then 3-x else 0

def incSupport (q : Nat) (xs : List Nat) : Nat := q + suml (xs.map incDeficit)

def aggregateQ : List Nat → Nat
  | [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] => aa+ab+bb+aab+abb+bbb+aabb+abbb+aabbb
  | _ => 0

def aggregateXA : List Nat → Nat
  | [aa,ab,_bb,aab,abb,_bbb,aabb,abbb,aabbb] => 2*aa+ab+2*aab+abb+2*aabb+abbb+2*aabbb
  | _ => 0

def aggregateXB : List Nat → Nat
  | [_aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] => ab+2*bb+aab+2*abb+3*bbb+2*aabb+3*abbb+3*aabbb
  | _ => 0

/-- Combined-incidence arithmetic filter.  If `n4,n5` are the numbers of incidence-4/5
vertices, cost≤23 leaves only `(n4,n5)=(0,0),(1,0),(2,0),(0,1)`.  For each such choice the
support deficit is exactly `24-X+n4+2*n5`, where `X` is total incidence, provided the residual
low-incidence total fits into the remaining low vertices. -/
def permitsCombinedArithmetic (q x : Nat) : Bool :=
  let test := fun n4 n5 =>
    let low := x - 4*n4 - 5*n5
    let k := 8 - n4 - n5
    4*n4 + 5*n5 ≤ x && low ≤ 3*k && 12 ≤ q + 24 - x + n4 + 2*n5
  test 0 0 || test 1 0 || test 2 0 || test 0 1

def permitsArithmetic (v : List Nat) : Bool :=
  permitsCombinedArithmetic (aggregateQ v) (aggregateXA v + aggregateXB v)

def exceptionalData : List (List Nat) := [
  [0, 1, 1, 3, 0, 0, 2, 0, 0],
  [0, 1, 0, 4, 0, 0, 0, 0, 1],
  [1, 1, 0, 1, 0, 0, 3, 0, 0],
  [1, 1, 0, 2, 1, 0, 2, 0, 0],
  [1, 3, 0, 3, 0, 0, 0, 0, 1],
  [2, 3, 0, 0, 0, 0, 3, 0, 0]]

/-- Semantic completeness of the bounded aggregate enumeration: every nonnegative integer
solution of the three exact edge equations occurs in `enumAggregates`. -/
theorem mem_enumAggregates_of_valid
    (aa ab bb aab abb bbb aabb abbb aabbb : Nat)
    (h1 : aa + aab + aabb + aabbb = 5)
    (h2 : bb + abb + 3*bbb + aabb + 3*abbb + 3*aabbb = 3)
    (h3 : ab + 2*aab + 2*abb + 4*aabb + 3*abbb + 6*aabbb = 15) :
    [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈ enumAggregates := by
  have hb := aggregate_bounds aa ab bb aab abb bbb aabb abbb aabbb h1 h2 h3
  rw [enumAggregates]
  rw [List.mem_flatMap]
  refine ⟨aa, ?_, ?_⟩
  · change aa ∈ List.range 6
    rw [List.mem_range]; omega
  rw [List.mem_flatMap]
  refine ⟨aab, ?_, ?_⟩
  · change aab ∈ List.range 6
    rw [List.mem_range]; omega
  rw [List.mem_flatMap]
  refine ⟨aabb, ?_, ?_⟩
  · change aabb ∈ List.range 4
    rw [List.mem_range]; omega
  rw [List.mem_flatMap]
  refine ⟨bb, ?_, ?_⟩
  · change bb ∈ List.range 4
    rw [List.mem_range]; omega
  rw [List.mem_flatMap]
  refine ⟨abb, ?_, ?_⟩
  · change abb ∈ List.range 4
    rw [List.mem_range]; omega
  rw [List.mem_flatMap]
  refine ⟨bbb, ?_, ?_⟩
  · change bbb ∈ List.range 2
    rw [List.mem_range]; omega
  rw [List.mem_flatMap]
  refine ⟨abbb, ?_, ?_⟩
  · change abbb ∈ List.range 2
    rw [List.mem_range]; omega
  dsimp only
  have hs : aa + aab + aabb ≤ 5 := by omega
  rw [if_pos hs]
  have ht : 2*aab + 2*abb + 4*aabb + 3*abbb + 6*(5 - (aa+aab+aabb)) ≤ 15 := by omega
  rw [if_pos ht]
  have hbbeq : bb + abb + 3*bbb + aabb + 3*abbb + 3*(5 - (aa+aab+aabb)) = 3 := by omega
  rw [if_pos hbbeq]
  have haabbb : aabbb = 5 - (aa + aab + aabb) := by omega
  have hab : ab = 15 - (2*aab + 2*abb + 4*aabb + 3*abbb + 6*(5 - (aa+aab+aabb))) := by omega
  simp [haabbb, hab]

end Aggregate

open Aggregate in
set_option maxRecDepth 100000 in
theorem aggregate_certificate_data :
    enumAggregates = aggregateData ∧
    aggregateData.length = 63 ∧
    aggregateData.all validAggregate = true ∧
    aggregateData.filter permitsArithmetic = exceptionalData ∧
    exceptionalData.length = 6 := by
  decide +kernel


/-- Quantified arithmetic compression: every valid aggregate shape-count vector passing the
combined cost/support arithmetic filter is one of the six explicit exceptional vectors. -/
theorem exceptional_aggregate_complete
    (aa ab bb aab abb bbb aabb abbb aabbb : Nat)
    (h1 : aa + aab + aabb + aabbb = 5)
    (h2 : bb + abb + 3*bbb + aabb + 3*abbb + 3*aabbb = 3)
    (h3 : ab + 2*aab + 2*abb + 4*aabb + 3*abbb + 6*aabbb = 15)
    (hperm : Aggregate.permitsArithmetic [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] = true) :
    [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈ Aggregate.exceptionalData := by
  have hm : [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈ Aggregate.enumAggregates :=
    Aggregate.mem_enumAggregates_of_valid aa ab bb aab abb bbb aabb abbb aabbb h1 h2 h3
  have hmdata : [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈ Aggregate.aggregateData := by
    rwa [aggregate_certificate_data.1] at hm
  have hf : [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈
      Aggregate.aggregateData.filter Aggregate.permitsArithmetic := by
    rw [List.mem_filter]
    exact ⟨hmdata, hperm⟩
  rwa [aggregate_certificate_data.2.2.2.1] at hf


/-- Exact arithmetic classification: the six exceptional vectors are precisely the valid
aggregate solutions passing the combined arithmetic filter. -/
theorem exceptional_aggregate_iff
    (aa ab bb aab abb bbb aabb abbb aabbb : Nat) :
    [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] ∈ Aggregate.exceptionalData ↔
      (aa + aab + aabb + aabbb = 5 ∧
       bb + abb + 3*bbb + aabb + 3*abbb + 3*aabbb = 3 ∧
       ab + 2*aab + 2*abb + 4*aabb + 3*abbb + 6*aabbb = 15) ∧
      Aggregate.permitsArithmetic [aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb] = true := by
  constructor
  · intro hm
    simp [Aggregate.exceptionalData] at hm
    rcases hm with hvec|hvec|hvec|hvec|hvec|hvec
    all_goals
      obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
      subst aa; subst ab; subst bb; subst aab; subst abb; subst bbb; subst aabb; subst abbb; subst aabbb
      decide +kernel
  · intro h
    exact exceptional_aggregate_complete aa ab bb aab abb bbb aabb abbb aabbb
      h.1.1 h.1.2.1 h.1.2.2 h.2


namespace TreeScan

inductive ONode where
  | mk (status pair : Nat) (children : List (Nat × ONode))

def ONode.status : ONode → Nat
  | .mk s _ _ => s
def ONode.pair : ONode → Nat
  | .mk _ p _ => p
def ONode.children : ONode → List (Nat × ONode)
  | .mk _ _ ch => ch

def childKeys (xs : List (Nat × ONode)) : List Nat := xs.map Prod.fst

/-- Candidate cliques containing edge `pair` and edge-disjoint from `cov`.
For cliques, edge-disjointness also implies the linearity condition: sharing two vertices
would mean sharing the edge between them. -/
def calcOptions (cov pair : Nat) : List Nat :=
  (edgeCandLists.getD pair []).filter fun ci =>
    Nat.land (candEdges.getD ci 0) cov == 0

def shapeNib (x i : Nat) : Nat := (x >>> (4*i)) &&& 15

def shapeLe (x target : Nat) : Bool :=
  shapeNib x 0 ≤ shapeNib target 0 && shapeNib x 1 ≤ shapeNib target 1 &&
  shapeNib x 2 ≤ shapeNib target 2 && shapeNib x 3 ≤ shapeNib target 3 &&
  shapeNib x 4 ≤ shapeNib target 4 && shapeNib x 5 ≤ shapeNib target 5 &&
  shapeNib x 6 ≤ shapeNib target 6 && shapeNib x 7 ≤ shapeNib target 7 &&
  shapeNib x 8 ≤ shapeNib target 8

def validOption (target inc sh : Nat) (ci : Nat) : Bool :=
  let inc' := inc + (candIncAdd.getD ci 0)
  let sh' := sh + (candShapeAdd.getD ci 0)
  incOk inc' && lcost inc' ≤ 23 && shapeLe sh' target

/-- Validate an explicit first-uncovered-edge search tree.  A full-cover leaf with exactly
the target shape vector is a solution and makes the validator reject the tree.  Thus a true
result certifies that the pruned shape-constrained scan has no solution. -/
def validNode : Nat → Nat → ONode → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, target, node, cov, inc, sh =>
      if cov == fullEdges then
        sh != target && node.status == 0 && node.pair == 255 && node.children.isEmpty
      else
        let pair := ctz23 (fullEdges ^^^ cov)
        let raw := calcOptions cov pair
        let opts := raw.filter fun ci => validOption target inc sh ci
        node.pair == pair &&
        if opts.isEmpty then
          node.status == 0 && node.children.isEmpty
        else
          node.status == 2 && childKeys node.children == opts &&
          node.children.all fun ch =>
            let ci := ch.1
            validNode fuel target ch.2
              (cov ||| (candEdges.getD ci 0))
              (inc + (candIncAdd.getD ci 0))
              (sh + (candShapeAdd.getD ci 0))


/-- Depth-bounded node count; depth 32 is far above the maximum possible exact-target
cover depth here because every exceptional vector has total shape count at most8. -/
def countNodes : Nat → ONode → Nat
  | 0, _ => 0
  | fuel+1, node =>
      1 + node.children.foldl (fun acc ch => acc + countNodes fuel ch.2) 0

def treeNodeCount (tree : ONode) : Nat := countNodes 32 tree

def validTree (target : Nat) (tree : ONode) : Bool :=
  validNode 32 target tree 0 0 0

def target0 : Nat := 33566992
def tree0 : ONode := (ONode.mk 2 0 [(1, (ONode.mk 2 1 [(13, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(37, (ONode.mk 0 10 []))])), (27, (ONode.mk 2 6 [(36, (ONode.mk 0 10 []))])), (30, (ONode.mk 2 6 [(33, (ONode.mk 0 10 []))]))]))])), (14, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))]))])), (15, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(37, (ONode.mk 0 10 []))])), (25, (ONode.mk 2 6 [(38, (ONode.mk 0 10 []))])), (28, (ONode.mk 2 6 [(35, (ONode.mk 0 10 []))]))]))]))])), (2, (ONode.mk 2 1 [(15, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (37, (ONode.mk 0 10 [])), (38, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))])), (28, (ONode.mk 2 6 [(32, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (35, (ONode.mk 0 10 [])), (38, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))])), (4, (ONode.mk 2 1 [(13, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (37, (ONode.mk 0 10 [])), (38, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))])), (30, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))])), (33, (ONode.mk 0 10 [])), (36, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))])), (5, (ONode.mk 2 1 [(9, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(28, (ONode.mk 2 6 [(35, (ONode.mk 0 10 []))])), (29, (ONode.mk 2 6 [(32, (ONode.mk 0 10 []))])), (30, (ONode.mk 2 6 [(33, (ONode.mk 0 10 []))]))]))])), (12, (ONode.mk 2 5 [(28, (ONode.mk 2 6 [(32, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))])), (15, (ONode.mk 2 2 [(16, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(37, (ONode.mk 0 10 []))])), (25, (ONode.mk 2 6 [(38, (ONode.mk 0 10 []))])), (28, (ONode.mk 2 6 [(35, (ONode.mk 0 10 []))]))]))]))])), (6, (ONode.mk 2 1 [(9, (ONode.mk 2 5 [(28, (ONode.mk 2 6 [(32, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (35, (ONode.mk 0 10 [])), (38, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))])), (30, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))])), (33, (ONode.mk 0 10 [])), (36, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))])), (7, (ONode.mk 2 1 [(9, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(28, (ONode.mk 2 6 [(35, (ONode.mk 0 10 []))])), (29, (ONode.mk 2 6 [(32, (ONode.mk 0 10 []))])), (30, (ONode.mk 2 6 [(33, (ONode.mk 0 10 []))]))]))])), (10, (ONode.mk 2 5 [(30, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))])), (36, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))])), (13, (ONode.mk 2 2 [(16, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(37, (ONode.mk 0 10 []))])), (27, (ONode.mk 2 6 [(36, (ONode.mk 0 10 []))])), (30, (ONode.mk 2 6 [(33, (ONode.mk 0 10 []))]))]))]))]))])

def target1 : Nat := 4294983696
def tree1 : ONode := (ONode.mk 2 0 [(1, (ONode.mk 2 1 [(13, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 0 9 [])), (38, (ONode.mk 0 8 []))])), (30, (ONode.mk 2 6 [(32, (ONode.mk 0 8 [])), (36, (ONode.mk 0 7 []))]))]))])), (15, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 0 9 [])), (38, (ONode.mk 0 8 []))])), (28, (ONode.mk 2 6 [(32, (ONode.mk 0 9 [])), (38, (ONode.mk 0 7 []))]))]))]))])), (3, (ONode.mk 0 1 [])), (5, (ONode.mk 2 1 [(9, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(28, (ONode.mk 2 6 [(32, (ONode.mk 0 9 [])), (38, (ONode.mk 0 7 []))])), (30, (ONode.mk 2 6 [(32, (ONode.mk 0 8 [])), (36, (ONode.mk 0 7 []))]))]))])), (15, (ONode.mk 2 2 [(16, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 0 9 [])), (38, (ONode.mk 0 8 []))])), (28, (ONode.mk 2 6 [(32, (ONode.mk 0 9 [])), (38, (ONode.mk 0 7 []))]))]))]))])), (7, (ONode.mk 2 1 [(9, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(28, (ONode.mk 2 6 [(32, (ONode.mk 0 9 [])), (38, (ONode.mk 0 7 []))])), (30, (ONode.mk 2 6 [(32, (ONode.mk 0 8 [])), (36, (ONode.mk 0 7 []))]))]))])), (13, (ONode.mk 2 2 [(16, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 0 9 [])), (38, (ONode.mk 0 8 []))])), (30, (ONode.mk 2 6 [(32, (ONode.mk 0 8 [])), (36, (ONode.mk 0 7 []))]))]))]))]))])

def target2 : Nat := 50335761
def tree2 : ONode := (ONode.mk 2 0 [(0, (ONode.mk 2 1 [(9, (ONode.mk 2 3 [(20, (ONode.mk 0 4 []))])), (10, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(30, (ONode.mk 0 6 []))]))])), (12, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(28, (ONode.mk 0 6 []))]))])), (13, (ONode.mk 2 2 [(16, (ONode.mk 0 4 []))])), (14, (ONode.mk 2 2 [(16, (ONode.mk 2 5 [(24, (ONode.mk 0 6 []))]))])), (15, (ONode.mk 2 2 [(16, (ONode.mk 0 3 []))]))])), (1, (ONode.mk 2 1 [(8, (ONode.mk 2 3 [(20, (ONode.mk 0 4 []))])), (14, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(33, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (35, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))]))]))])), (2, (ONode.mk 2 1 [(8, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(37, (ONode.mk 0 10 []))])), (27, (ONode.mk 2 6 [(36, (ONode.mk 0 10 []))])), (28, (ONode.mk 2 6 [(35, (ONode.mk 0 10 []))])), (29, (ONode.mk 2 6 [(32, (ONode.mk 0 10 []))])), (30, (ONode.mk 0 6 []))]))])), (15, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(35, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))])), (37, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))])), (4, (ONode.mk 2 1 [(8, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(37, (ONode.mk 0 10 []))])), (25, (ONode.mk 2 6 [(38, (ONode.mk 0 10 []))])), (28, (ONode.mk 0 6 [])), (29, (ONode.mk 2 6 [(32, (ONode.mk 0 10 []))])), (30, (ONode.mk 2 6 [(33, (ONode.mk 0 10 []))]))]))])), (13, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(33, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (37, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))])), (5, (ONode.mk 2 1 [(8, (ONode.mk 2 2 [(16, (ONode.mk 0 4 []))])), (12, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(33, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (37, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))])), (6, (ONode.mk 2 1 [(8, (ONode.mk 2 2 [(16, (ONode.mk 2 5 [(24, (ONode.mk 0 6 [])), (25, (ONode.mk 2 6 [(38, (ONode.mk 0 10 []))])), (27, (ONode.mk 2 6 [(36, (ONode.mk 0 10 []))])), (28, (ONode.mk 2 6 [(35, (ONode.mk 0 10 []))])), (30, (ONode.mk 2 6 [(33, (ONode.mk 0 10 []))]))]))])), (9, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(33, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (35, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))]))]))])), (7, (ONode.mk 2 1 [(8, (ONode.mk 2 2 [(16, (ONode.mk 0 3 []))])), (10, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(35, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))])), (37, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))]))])

def target3 : Nat := 33628177
def tree3 : ONode := (ONode.mk 2 0 [(0, (ONode.mk 2 1 [(9, (ONode.mk 2 3 [(20, (ONode.mk 0 4 [])), (21, (ONode.mk 2 5 [(28, (ONode.mk 2 6 [(35, (ONode.mk 0 10 []))])), (30, (ONode.mk 2 6 [(33, (ONode.mk 0 10 []))]))]))])), (10, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(30, (ONode.mk 2 6 [(32, (ONode.mk 0 8 [])), (36, (ONode.mk 0 7 []))]))]))])), (12, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(28, (ONode.mk 2 6 [(32, (ONode.mk 0 9 [])), (38, (ONode.mk 0 7 []))]))]))])), (13, (ONode.mk 2 2 [(16, (ONode.mk 0 4 [])), (19, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(37, (ONode.mk 0 10 []))])), (30, (ONode.mk 2 6 [(33, (ONode.mk 0 10 []))]))]))])), (14, (ONode.mk 2 2 [(16, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 0 9 [])), (38, (ONode.mk 0 8 []))]))]))])), (15, (ONode.mk 2 2 [(16, (ONode.mk 0 3 [])), (17, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(37, (ONode.mk 0 10 []))])), (28, (ONode.mk 2 6 [(35, (ONode.mk 0 10 []))]))]))]))])), (1, (ONode.mk 2 1 [(8, (ONode.mk 2 3 [(20, (ONode.mk 0 4 [])), (21, (ONode.mk 2 5 [(24, (ONode.mk 0 6 [])), (25, (ONode.mk 2 6 [(38, (ONode.mk 0 10 []))])), (27, (ONode.mk 2 6 [(36, (ONode.mk 0 10 []))])), (28, (ONode.mk 2 6 [(35, (ONode.mk 0 10 []))])), (30, (ONode.mk 2 6 [(33, (ONode.mk 0 10 []))]))]))])), (13, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(33, (ONode.mk 0 9 [])), (35, (ONode.mk 0 8 [])), (37, (ONode.mk 0 7 []))])), (27, (ONode.mk 2 6 [(31, (ONode.mk 0 8 []))]))]))])), (14, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 0 9 []))])), (33, (ONode.mk 2 9 [(45, (ONode.mk 2 10 [(53, (ONode.mk 0 12 []))]))])), (35, (ONode.mk 2 8 [(43, (ONode.mk 2 10 [(51, (ONode.mk 0 13 []))]))])), (36, (ONode.mk 2 7 [(39, (ONode.mk 0 9 [])), (42, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 0 8 [])), (40, (ONode.mk 0 10 []))]))])), (24, (ONode.mk 2 6 [(31, (ONode.mk 2 8 [(43, (ONode.mk 0 9 []))]))]))])), (15, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(33, (ONode.mk 0 9 [])), (35, (ONode.mk 0 8 [])), (37, (ONode.mk 0 7 []))])), (25, (ONode.mk 2 6 [(31, (ONode.mk 0 9 []))]))]))]))])), (2, (ONode.mk 2 1 [(8, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 0 9 [])), (37, (ONode.mk 0 10 [])), (38, (ONode.mk 0 8 []))])), (27, (ONode.mk 2 6 [(36, (ONode.mk 2 10 [(53, (ONode.mk 0 15 []))]))])), (28, (ONode.mk 2 6 [(32, (ONode.mk 0 9 [])), (35, (ONode.mk 0 10 [])), (38, (ONode.mk 0 7 []))])), (29, (ONode.mk 2 6 [(32, (ONode.mk 2 10 [(53, (ONode.mk 0 14 []))]))])), (30, (ONode.mk 2 6 [(32, (ONode.mk 0 8 [])), (36, (ONode.mk 0 7 []))]))]))])), (15, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 0 9 [])), (44, (ONode.mk 0 10 []))])), (35, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))])), (36, (ONode.mk 2 7 [(39, (ONode.mk 0 9 [])), (42, (ONode.mk 0 10 []))])), (37, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 0 8 []))]))])), (24, (ONode.mk 2 6 [(31, (ONode.mk 2 8 [(43, (ONode.mk 0 9 [])), (44, (ONode.mk 0 10 []))])), (37, (ONode.mk 2 10 [(46, (ONode.mk 2 13 [(60, (ONode.mk 0 15 []))]))]))])), (28, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 0 9 [])), (42, (ONode.mk 0 10 []))])), (35, (ONode.mk 2 10 [(46, (ONode.mk 2 13 [(60, (ONode.mk 0 14 []))]))]))]))]))])), (4, (ONode.mk 2 1 [(8, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 0 9 [])), (37, (ONode.mk 0 10 [])), (38, (ONode.mk 0 8 []))])), (25, (ONode.mk 2 6 [(38, (ONode.mk 2 10 [(51, (ONode.mk 0 16 []))]))])), (28, (ONode.mk 2 6 [(32, (ONode.mk 0 9 [])), (38, (ONode.mk 0 7 []))])), (29, (ONode.mk 2 6 [(32, (ONode.mk 2 10 [(51, (ONode.mk 0 14 []))]))])), (30, (ONode.mk 2 6 [(32, (ONode.mk 0 8 [])), (33, (ONode.mk 0 10 [])), (36, (ONode.mk 0 7 []))]))]))])), (13, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 0 9 [])), (44, (ONode.mk 0 10 []))])), (33, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (36, (ONode.mk 2 7 [(39, (ONode.mk 0 9 []))])), (37, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 0 8 [])), (40, (ONode.mk 0 10 []))]))])), (24, (ONode.mk 2 6 [(31, (ONode.mk 2 8 [(43, (ONode.mk 0 9 [])), (44, (ONode.mk 0 10 []))])), (37, (ONode.mk 2 10 [(46, (ONode.mk 2 12 [(58, (ONode.mk 0 16 []))]))]))])), (30, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 0 8 [])), (40, (ONode.mk 0 10 []))])), (33, (ONode.mk 2 10 [(46, (ONode.mk 2 12 [(58, (ONode.mk 0 14 []))]))]))]))]))])), (5, (ONode.mk 2 1 [(8, (ONode.mk 2 2 [(16, (ONode.mk 0 4 [])), (19, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(37, (ONode.mk 0 10 []))])), (25, (ONode.mk 2 6 [(38, (ONode.mk 0 10 []))])), (28, (ONode.mk 0 6 [])), (29, (ONode.mk 2 6 [(32, (ONode.mk 0 10 []))])), (30, (ONode.mk 2 6 [(33, (ONode.mk 0 10 []))]))]))])), (9, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(33, (ONode.mk 0 9 [])), (35, (ONode.mk 0 8 [])), (37, (ONode.mk 0 7 []))])), (29, (ONode.mk 2 6 [(31, (ONode.mk 0 7 []))]))]))])), (12, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 0 9 [])), (44, (ONode.mk 0 10 []))])), (33, (ONode.mk 2 9 [(45, (ONode.mk 2 10 [(53, (ONode.mk 0 11 []))]))])), (36, (ONode.mk 2 7 [(39, (ONode.mk 0 9 []))])), (37, (ONode.mk 2 7 [(39, (ONode.mk 2 10 [(47, (ONode.mk 0 13 []))]))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 0 8 [])), (40, (ONode.mk 0 10 []))]))])), (28, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 0 9 []))]))]))])), (15, (ONode.mk 2 2 [(16, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(33, (ONode.mk 0 9 [])), (35, (ONode.mk 0 8 [])), (37, (ONode.mk 0 7 []))])), (25, (ONode.mk 2 6 [(31, (ONode.mk 0 9 []))]))]))]))])), (6, (ONode.mk 2 1 [(8, (ONode.mk 2 2 [(16, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 0 9 [])), (38, (ONode.mk 0 8 []))])), (25, (ONode.mk 2 6 [(38, (ONode.mk 2 10 [(47, (ONode.mk 0 16 []))]))])), (27, (ONode.mk 2 6 [(36, (ONode.mk 2 10 [(47, (ONode.mk 0 15 []))]))])), (28, (ONode.mk 2 6 [(32, (ONode.mk 0 9 [])), (35, (ONode.mk 0 10 [])), (38, (ONode.mk 0 7 []))])), (30, (ONode.mk 2 6 [(32, (ONode.mk 0 8 [])), (33, (ONode.mk 0 10 [])), (36, (ONode.mk 0 7 []))]))]))])), (9, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 0 9 []))])), (33, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (35, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))])), (36, (ONode.mk 2 7 [(39, (ONode.mk 0 9 [])), (42, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 0 8 [])), (40, (ONode.mk 0 10 []))]))])), (28, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 0 9 [])), (42, (ONode.mk 0 10 []))])), (35, (ONode.mk 2 10 [(46, (ONode.mk 2 11 [(54, (ONode.mk 0 16 []))]))]))])), (30, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 0 8 [])), (40, (ONode.mk 0 10 []))])), (33, (ONode.mk 2 10 [(46, (ONode.mk 2 11 [(54, (ONode.mk 0 15 []))]))]))]))]))])), (7, (ONode.mk 2 1 [(8, (ONode.mk 2 2 [(16, (ONode.mk 0 3 [])), (17, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(37, (ONode.mk 0 10 []))])), (27, (ONode.mk 2 6 [(36, (ONode.mk 0 10 []))])), (28, (ONode.mk 2 6 [(35, (ONode.mk 0 10 []))])), (29, (ONode.mk 2 6 [(32, (ONode.mk 0 10 []))])), (30, (ONode.mk 0 6 []))]))])), (9, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(33, (ONode.mk 0 9 [])), (35, (ONode.mk 0 8 [])), (37, (ONode.mk 0 7 []))])), (29, (ONode.mk 2 6 [(31, (ONode.mk 0 7 []))]))]))])), (10, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 0 9 [])), (44, (ONode.mk 0 10 []))])), (35, (ONode.mk 2 8 [(43, (ONode.mk 2 10 [(51, (ONode.mk 0 11 []))]))])), (36, (ONode.mk 2 7 [(39, (ONode.mk 0 9 [])), (42, (ONode.mk 0 10 []))])), (37, (ONode.mk 2 7 [(39, (ONode.mk 2 10 [(47, (ONode.mk 0 12 []))]))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 0 8 []))]))])), (30, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 0 8 []))]))]))])), (13, (ONode.mk 2 2 [(16, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(33, (ONode.mk 0 9 [])), (35, (ONode.mk 0 8 [])), (37, (ONode.mk 0 7 []))])), (27, (ONode.mk 2 6 [(31, (ONode.mk 0 8 []))]))]))]))]))])

def target4 : Nat := 4294979633
def tree4 : ONode := (ONode.mk 2 0 [(0, (ONode.mk 2 1 [(9, (ONode.mk 2 3 [(20, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(28, (ONode.mk 2 6 [(32, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))])), (30, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))])), (36, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))]))])), (11, (ONode.mk 0 5 [])), (13, (ONode.mk 2 2 [(16, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))])), (30, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))])), (36, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))]))])), (15, (ONode.mk 2 2 [(16, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))])), (28, (ONode.mk 2 6 [(32, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))]))]))])), (1, (ONode.mk 2 1 [(8, (ONode.mk 2 3 [(20, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))])), (26, (ONode.mk 0 6 [])), (28, (ONode.mk 2 6 [(32, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))])), (30, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))])), (36, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))]))])), (13, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))])), (34, (ONode.mk 0 10 [])), (36, (ONode.mk 2 7 [(39, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))]))])), (24, (ONode.mk 2 6 [(31, (ONode.mk 2 8 [(43, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))]))])), (30, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))]))]))]))])), (15, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))])), (34, (ONode.mk 0 10 [])), (36, (ONode.mk 2 7 [(39, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))]))])), (24, (ONode.mk 2 6 [(31, (ONode.mk 2 8 [(43, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))]))])), (28, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))]))]))]))]))])), (3, (ONode.mk 2 1 [(8, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))])), (28, (ONode.mk 2 6 [(32, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))])), (30, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))])), (36, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))])), (5, (ONode.mk 2 1 [(8, (ONode.mk 2 2 [(16, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))])), (26, (ONode.mk 0 6 [])), (28, (ONode.mk 2 6 [(32, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))])), (30, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))])), (36, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))]))])), (9, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))])), (34, (ONode.mk 0 10 [])), (36, (ONode.mk 2 7 [(39, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))]))])), (28, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))]))])), (30, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))]))]))]))])), (15, (ONode.mk 2 2 [(16, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))])), (34, (ONode.mk 0 10 [])), (36, (ONode.mk 2 7 [(39, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))]))])), (24, (ONode.mk 2 6 [(31, (ONode.mk 2 8 [(43, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))]))])), (28, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))]))]))]))]))])), (7, (ONode.mk 2 1 [(8, (ONode.mk 2 2 [(16, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(24, (ONode.mk 2 6 [(36, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))])), (26, (ONode.mk 0 6 [])), (28, (ONode.mk 2 6 [(32, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))])), (30, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))])), (36, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))]))])), (9, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))])), (34, (ONode.mk 0 10 [])), (36, (ONode.mk 2 7 [(39, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))]))])), (28, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))]))])), (30, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))]))]))]))])), (13, (ONode.mk 2 2 [(16, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(32, (ONode.mk 2 8 [(43, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))])), (34, (ONode.mk 0 10 [])), (36, (ONode.mk 2 7 [(39, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))])), (38, (ONode.mk 2 7 [(39, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))]))])), (24, (ONode.mk 2 6 [(31, (ONode.mk 2 8 [(43, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))]))])), (30, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))]))]))]))]))]))])

def target5 : Nat := 50331698
def tree5 : ONode := (ONode.mk 2 0 [(0, (ONode.mk 2 1 [(8, (ONode.mk 2 2 [(16, (ONode.mk 2 3 [(20, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(25, (ONode.mk 0 6 [])), (27, (ONode.mk 0 6 [])), (29, (ONode.mk 0 6 []))]))]))]))])), (10, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(35, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))])), (37, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))])), (12, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(33, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (37, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))])), (14, (ONode.mk 2 2 [(16, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(33, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (35, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))]))]))]))])), (2, (ONode.mk 2 1 [(8, (ONode.mk 2 4 [(22, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(35, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))])), (37, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))])), (27, (ONode.mk 2 6 [(31, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))])), (29, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))]))])), (4, (ONode.mk 2 1 [(8, (ONode.mk 2 3 [(20, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(33, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (37, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))])), (25, (ONode.mk 2 6 [(31, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))])), (29, (ONode.mk 2 6 [(31, (ONode.mk 2 7 [(39, (ONode.mk 0 10 []))]))]))]))]))])), (6, (ONode.mk 2 1 [(8, (ONode.mk 2 2 [(16, (ONode.mk 2 5 [(23, (ONode.mk 2 6 [(33, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))])), (35, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))])), (25, (ONode.mk 2 6 [(31, (ONode.mk 2 9 [(45, (ONode.mk 0 10 []))]))])), (27, (ONode.mk 2 6 [(31, (ONode.mk 2 8 [(43, (ONode.mk 0 10 []))]))]))]))]))]))])

set_option maxRecDepth 1000000 in
theorem tree0_scan_valid : validTree target0 tree0 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem tree1_scan_valid : validTree target1 tree1 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem tree2_scan_valid : validTree target2 tree2 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem tree3_scan_valid : validTree target3 tree3 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem tree4_scan_valid : validTree target4 tree4 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem tree5_scan_valid : validTree target5 tree5 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem exception_tree_node_counts :
    treeNodeCount tree0 = 112 ∧ treeNodeCount tree1 = 53 ∧
    treeNodeCount tree2 = 98 ∧ treeNodeCount tree3 = 326 ∧
    treeNodeCount tree4 = 245 ∧ treeNodeCount tree5 = 72 ∧
    treeNodeCount tree0 + treeNodeCount tree1 + treeNodeCount tree2 +
      treeNodeCount tree3 + treeNodeCount tree4 + treeNodeCount tree5 = 906 := by
  decide +kernel

theorem order8_exception_tree_scans_valid :
    validTree target0 tree0 = true ∧ validTree target1 tree1 = true ∧
    validTree target2 tree2 = true ∧ validTree target3 tree3 = true ∧
    validTree target4 tree4 = true ∧ validTree target5 tree5 = true :=
  ⟨tree0_scan_valid, tree1_scan_valid, tree2_scan_valid,
   tree3_scan_valid, tree4_scan_valid, tree5_scan_valid⟩

end TreeScan

#print axioms adjacency_table_is_C5_join_K3
#print axioms candidate_clique_table_valid
#print axioms edge_candidate_lists_valid
#print axioms aggregate_certificate_data
#print axioms exceptional_aggregate_complete
#print axioms exceptional_aggregate_iff
#print axioms TreeScan.exception_tree_node_counts
#print axioms TreeScan.order8_exception_tree_scans_valid

end Order8BitDFS
