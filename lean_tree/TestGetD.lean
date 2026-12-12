import Mathlib.Tactic
example (l:List Nat) (i:Nat) (hi:i<l.length) : l.getD i 0 = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]
