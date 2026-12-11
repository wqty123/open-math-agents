import Mathlib.Tactic

def ap3 (a b c : ZMod 13) : Prop := a + b = 2*c ∨ a + c = 2*b ∨ b + c = 2*a
instance ap3dec (a b c : ZMod 13) : Decidable (ap3 a b c) := by
  unfold ap3
  infer_instance

def distinctPairs4 (a d e f : ZMod 13) : Prop :=
  a ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 ∧ f ≠ 0 ∧
  a ≠ d ∧ a ≠ -d ∧ a ≠ e ∧ a ≠ -e ∧ a ≠ f ∧ a ≠ -f ∧
  d ≠ e ∧ d ≠ -e ∧ d ≠ f ∧ d ≠ -f ∧
  e ≠ f ∧ e ≠ -f
instance distinctPairs4dec (a d e f : ZMod 13) : Decidable (distinctPairs4 a d e f) := by
  unfold distinctPairs4
  infer_instance

theorem adef_sign_face_obstruction1 :
    ∀ a d e f : ZMod 13,
      distinctPairs4 a d e f →
      ¬ (ap3 a d f ∧ ap3 (-d) e f ∧ ap3 (-a) (-e) f ∧ ap3 a (-d) (-e)) := by
  decide

theorem adef_sign_face_obstruction2 :
    ∀ a d e f : ZMod 13,
      distinctPairs4 a d e f →
      ¬ (ap3 a d f ∧ ap3 (-d) e f ∧ ap3 (-a) (-e) f ∧ ap3 (-a) d e) := by
  decide
#print axioms adef_sign_face_obstruction1
#print axioms adef_sign_face_obstruction2
