import E19m.LowcliqueForwardScanExecKeyTreeBridge
open Finset E19Atomic E19AtomicMask E19Sat E19E2E
example (X : Fam) : img (Equiv.refl _) X = X := by
  rw [E19Sat.img]
  have h : (Equiv.refl (Fin 13)).toEmbedding = Function.Embedding.refl (Fin 13) := rfl
  rw [h]
  trans X.image id
  · apply Finset.image_congr
    intro x hx
    simp [Finset.map_refl]
  · exact Finset.image_id
