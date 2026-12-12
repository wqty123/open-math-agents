import Mathlib.Tactic
#check of_decide_eq_true
#check decide_eq_true_eq
#check decide_eq_true
#check decide_eq_false_iff_not
example (m:Nat) (h:m≠0) : decide (m≠0)=true := by exact decide_eq_true h
