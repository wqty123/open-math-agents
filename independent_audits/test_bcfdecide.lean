import Mathlib.Tactic

def ap3 (a b c : ZMod 13) : Prop := a + b = 2*c ∨ a + c = 2*b ∨ b + c = 2*a
instance ap3dec (a b c : ZMod 13) : Decidable (ap3 a b c) := by
  unfold ap3
  infer_instance

theorem bcf_sign_face_obstruction :
    ∀ u v w : ZMod 13,
      u ≠ 0 → v ≠ 0 → w ≠ 0 →
      u ≠ v → u ≠ -v →
      u ≠ w → u ≠ -w →
      v ≠ w → v ≠ -w →
      ¬ (ap3 u v w ∧ ap3 (-u) w (-v) ∧ ap3 u (-w) (-v)) := by
  decide
#print axioms bcf_sign_face_obstruction
