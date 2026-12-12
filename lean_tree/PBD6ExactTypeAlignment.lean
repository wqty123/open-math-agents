import Mathlib

/-!
Alignment between the ten exact terminal nodes of the kernelized PBD6 census and the
type-indexed representatives used by padding classification.

The census exact indices are ordered here by the padding type index they match.  Thus no
additional permutation is needed between census exact type order and `designOf` type order.
-/

namespace E19PBD6ExactTypeAlign

def exactIndices : List ℕ := [15, 19, 68, 85, 249, 323, 361, 383, 557, 591]

def paddingDesignOf : ℕ → List ℕ
  | 0 => [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  | 1 => [3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 56]
  | 2 => [3, 5, 6, 9, 10, 17, 18, 33, 34, 60]
  | 3 => [3, 5, 6, 9, 10, 17, 20, 24, 33, 44, 50]
  | 4 => [3, 5, 6, 9, 18, 28, 36, 42, 49]
  | 5 => [3, 5, 9, 14, 18, 20, 24, 34, 36, 40, 49]
  | 6 => [3, 5, 9, 17, 33, 62]
  | 7 => [3, 5, 9, 18, 20, 24, 46, 49]
  | 8 => [3, 12, 21, 26, 38, 41, 48]
  | 9 => [63]
  | _ => []

def exactNodeRows : List (ℕ × List ℕ) := [
  (15, [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]),
  (19, [3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 56]),
  (68, [3, 5, 6, 9, 10, 17, 18, 33, 34, 60]),
  (85, [3, 5, 6, 9, 10, 17, 20, 24, 33, 44, 50]),
  (249, [3, 5, 6, 9, 18, 28, 36, 42, 49]),
  (323, [3, 5, 9, 14, 18, 20, 24, 34, 36, 40, 49]),
  (361, [3, 5, 9, 17, 33, 62]),
  (383, [3, 5, 9, 18, 20, 24, 46, 49]),
  (557, [3, 12, 21, 26, 38, 41, 48]),
  (591, [63])]

def checkExactTypeAlignment : Bool :=
  decide (exactNodeRows.map Prod.fst = exactIndices) &&
  ((List.range 10).all fun ty =>
    decide ((exactNodeRows.getD ty (0, [])).2 = paddingDesignOf ty))

theorem checkExactTypeAlignment_true : checkExactTypeAlignment = true := by
  decide

end E19PBD6ExactTypeAlign
