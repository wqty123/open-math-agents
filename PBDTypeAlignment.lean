import Mathlib

/-!
Finite alignment checker between computational padding type indices and handwritten PBD labels.
-/

namespace E19PBDTypeAlign

def bit (m i : ℕ) : ℕ := (m >>> i) &&& 1

def imageMask (p : List ℕ) (m : ℕ) : ℕ :=
  (bit m 0 <<< p.getD 0 0) ||| (bit m 1 <<< p.getD 1 0) |||
  (bit m 2 <<< p.getD 2 0) ||| (bit m 3 <<< p.getD 3 0) |||
  (bit m 4 <<< p.getD 4 0) ||| (bit m 5 <<< p.getD 5 0)

def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat (xs : List ℕ) : List ℕ := xs.foldr insertNat []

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

def handwrittenDesignOf : ℕ → List ℕ
  | 0 => [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]
  | 1 => [3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 56]
  | 2 => [3, 5, 6, 9, 10, 17, 18, 33, 34, 60]
  | 3 => [3, 5, 6, 9, 10, 17, 28, 33, 36, 40, 50]
  | 4 => [3, 5, 9, 17, 33, 62]
  | 5 => [3, 5, 6, 9, 20, 26, 34, 44, 49]
  | 6 => [3, 5, 9, 14, 18, 20, 24, 34, 36, 40, 49]
  | 7 => [3, 5, 9, 30, 34, 36, 40, 49]
  | 8 => [3, 13, 22, 24, 36, 42, 49]
  | 9 => [63]
  | _ => []

def alignmentRows : List (List ℕ) := [
  [0, 0, 0, 1, 2, 3, 4, 5],
  [1, 1, 0, 1, 2, 3, 4, 5],
  [2, 2, 0, 1, 2, 3, 4, 5],
  [3, 3, 0, 1, 2, 3, 5, 4],
  [4, 5, 0, 1, 2, 3, 5, 4],
  [5, 6, 0, 1, 2, 3, 4, 5],
  [6, 4, 0, 1, 2, 3, 4, 5],
  [7, 7, 0, 1, 2, 3, 5, 4],
  [8, 8, 0, 1, 2, 5, 3, 4],
  [9, 9, 0, 1, 2, 3, 4, 5]]


def checkAlignmentRow (xs : List ℕ) : Bool :=
  let ty := xs.getD 0 0
  let label := xs.getD 1 0
  let perm := [xs.getD 2 0,xs.getD 3 0,xs.getD 4 0,xs.getD 5 0,xs.getD 6 0,xs.getD 7 0]
  sortNat ((paddingDesignOf ty).map (imageMask perm)) == sortNat (handwrittenDesignOf label)

def checkAlignment : Bool := alignmentRows.all checkAlignmentRow

theorem checkAlignment_true : checkAlignment = true := by
  decide

end E19PBDTypeAlign
