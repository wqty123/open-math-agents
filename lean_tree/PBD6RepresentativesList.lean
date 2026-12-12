import Mathlib

/-!
List-form canonical representatives for the ten PBD(6) types.

The list checker is intentionally simple so kernel reduction is fast.  It validates the
canonical structures used by the handwritten census; conversion to finset incidence objects is a
separate transport layer.
-/

namespace E19PBD6Reps

def pairCoverCountList (D : List (List (Fin 6))) (i j : Fin 6) : ℕ :=
  (D.filter fun q => q.contains i && q.contains j).length

def checkPBD6List (D : List (List (Fin 6))) : Bool :=
  (D.all fun q => 2 ≤ q.length) &&
    ((List.finRange 6).all fun i =>
      (List.finRange 6).all fun j =>
        (i == j) || (pairCoverCountList D i j == 1))


def D0L : List (List (Fin 6)) :=
  [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [1, 2], [1, 3], [1, 4], [1, 5], [2, 3], [2, 4], [2, 5], [3, 4], [3, 5], [4, 5]]

theorem checkPBD6List_D0 : checkPBD6List D0L = true := by
  decide

def D1L : List (List (Fin 6)) :=
  [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [1, 2], [1, 3], [1, 4], [1, 5], [2, 3], [2, 4], [2, 5], [3, 4, 5]]

theorem checkPBD6List_D1 : checkPBD6List D1L = true := by
  decide

def D2L : List (List (Fin 6)) :=
  [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [1, 2], [1, 3], [1, 4], [1, 5], [2, 3, 4, 5]]

theorem checkPBD6List_D2 : checkPBD6List D2L = true := by
  decide

def D3L : List (List (Fin 6)) :=
  [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [1, 2], [1, 3], [1, 4, 5], [2, 3, 4], [2, 5], [3, 5]]

theorem checkPBD6List_D3 : checkPBD6List D3L = true := by
  decide

def D4L : List (List (Fin 6)) :=
  [[0, 1], [0, 2], [0, 3], [0, 4], [0, 5], [1, 2, 3, 4, 5]]

theorem checkPBD6List_D4 : checkPBD6List D4L = true := by
  decide

def D5L : List (List (Fin 6)) :=
  [[0, 1], [0, 2], [0, 3], [0, 4, 5], [1, 2], [1, 3, 4], [1, 5], [2, 3, 5], [2, 4]]

theorem checkPBD6List_D5 : checkPBD6List D5L = true := by
  decide

def D6L : List (List (Fin 6)) :=
  [[0, 1], [0, 2], [0, 3], [0, 4, 5], [1, 2, 3], [1, 4], [1, 5], [2, 4], [2, 5], [3, 4], [3, 5]]

theorem checkPBD6List_D6 : checkPBD6List D6L = true := by
  decide

def D7L : List (List (Fin 6)) :=
  [[0, 1], [0, 2], [0, 3], [0, 4, 5], [1, 2, 3, 4], [1, 5], [2, 5], [3, 5]]

theorem checkPBD6List_D7 : checkPBD6List D7L = true := by
  decide

def D8L : List (List (Fin 6)) :=
  [[0, 1], [0, 2, 3], [0, 4, 5], [1, 2, 4], [1, 3, 5], [2, 5], [3, 4]]

theorem checkPBD6List_D8 : checkPBD6List D8L = true := by
  decide

def D9L : List (List (Fin 6)) :=
  [[0, 1, 2, 3, 4, 5]]

theorem checkPBD6List_D9 : checkPBD6List D9L = true := by
  decide

end E19PBD6Reps
