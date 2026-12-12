import Mathlib.Tactic
#check Finset.map_eq_image
#check Finset.map_eq_image_symm
#check Finset.nonempty_image_iff
#check Finset.Nonempty.image
#check Finset.Nonempty.map
#check Finset.Nonempty.of_image
example (e:Fin 13≃Fin 13)(B:Finset(Fin 13)) : (B.map e.toEmbedding).Nonempty ↔ B.Nonempty := by
  constructor
  · intro h
    rw [Finset.map_eq_image] at h
    exact Finset.Nonempty.of_image h
  · intro h
    exact h.map
