import CompletionMapCommute

/-!
# Pullback of proper subtype colorings along a finite vertex embedding

If a family `L` maps onto a colored family under a vertex embedding, then the proper subtype
coloring pulls back to `L` with no semantic loss.
-/

namespace Fin13ImageColoringTransport

open Finset
open scoped Classical

theorem exists_fin13SubtypeColoring_of_imageSubtypeColoring
    (L Lc : Finset (Finset (Fin 13))) (e : Fin 13 ↪ Fin 13)
    (himage : L.image (Finset.map e) = Lc)
    (c0 : Lc → Fin 13)
    (hproper0 : ∀ A B : Lc, A ≠ B → (A.val ∩ B.val).Nonempty → c0 A ≠ c0 B) :
    ∃ d : L → Fin 13, ∀ A B : L, A ≠ B →
      (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  refine ⟨fun A => c0 ⟨A.val.map e, ?_⟩, ?_⟩
  · rw [← himage]
    exact Finset.mem_image.mpr ⟨A.val, A.property, rfl⟩
  intro A B hne hinter
  let A0 : Lc := ⟨A.val.map e, by
    rw [← himage]
    exact Finset.mem_image.mpr ⟨A.val, A.property, rfl⟩⟩
  let B0 : Lc := ⟨B.val.map e, by
    rw [← himage]
    exact Finset.mem_image.mpr ⟨B.val, B.property, rfl⟩⟩
  have hne0 : A0 ≠ B0 := by
    intro h
    apply hne
    apply Subtype.ext
    have hval : A0.val = B0.val := congrArg Subtype.val h
    exact Finset.map_injective e hval
  have hmeet0 : (A0.val ∩ B0.val).Nonempty := by
    rcases hinter with ⟨x,hx⟩
    have hxAB := Finset.mem_inter.mp hx
    refine ⟨e x, ?_⟩
    apply Finset.mem_inter.mpr
    constructor
    · exact Finset.mem_map.mpr ⟨x,hxAB.1,rfl⟩
    · exact Finset.mem_map.mpr ⟨x,hxAB.2,rfl⟩
  exact hproper0 A0 B0 hne0 hmeet0

#print axioms exists_fin13SubtypeColoring_of_imageSubtypeColoring

end Fin13ImageColoringTransport
