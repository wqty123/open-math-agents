import SizeInterScanSemantics
import E19m.Sat
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Small adapters for the frozen L3 leaf endpoint shape.
-/

namespace L3EndpointAdapters

open SizeInterMaximality SizeInterScanSemantics E19Sat

variable {V : Type} [DecidableEq V]

/-- The endpoint's inclusive filter count is the scan's self-exclusive intersection
count plus one, for every nonempty member of the family. -/
theorem filterIntersects_card_eq_interCount_add_one
    (H : Finset (Finset V)) {x : Finset V}
    (hx : x ∈ H) (hnonempty : x.Nonempty) :
    (H.filter fun b => Intersects b x).card = interCount H x + 1 := by
  classical
  have hcount : interCount H x = ((H.erase x).filter fun b => Intersects b x).card := by
    unfold interCount
    rw [Finset.sum_boole (fun m => m ≠ x ∧ Intersects m x) H]
    have hfs : H.filter (fun m => m ≠ x ∧ Intersects m x) =
        (H.erase x).filter fun m => Intersects m x := by
      ext m
      simp [Finset.mem_filter, Finset.mem_erase, and_comm, and_left_comm, and_assoc]
    rw [hfs]
    simp
  have hset : H.filter (fun b => Intersects b x) =
      insert x ((H.erase x).filter fun b => Intersects b x) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hb
      by_cases hbxy : b = x
      · exact Or.inl hbxy
      · exact Or.inr ⟨⟨hbxy, hb.1⟩, hb.2⟩
    · intro hb
      rcases hb with rfl | ⟨⟨hbne, hbH⟩, hbint⟩
      · exact ⟨hx, by simpa [Intersects] using hnonempty⟩
      · exact ⟨hbH, hbint⟩
  have hxnot : x ∉ (H.erase x).filter fun b => Intersects b x := by
    simp
  rw [hset, Finset.card_insert_of_notMem hxnot, ← hcount]

/-- Endpoint-style size and inclusive filter-count maximality is exactly the existing
`MaximalSI` predicate when every family member is nonempty. -/
theorem maximalSI_iff_filterIntersects
    {H : Finset (Finset V)} {x : Finset V}
    (hx : x ∈ H) (hnonempty : ∀ a ∈ H, a.Nonempty) :
    ((∀ m ∈ H, m.card ≤ x.card) ∧
      (∀ m ∈ H, m.card = x.card →
        (H.filter fun b => Intersects b m).card ≤
          (H.filter fun b => Intersects b x).card)) ↔
    (∀ m ∈ H, m.card ≤ x.card) ∧
      (∀ m ∈ H, m.card = x.card → interCount H m ≤ interCount H x) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro m hm hcard
    have hz := h.2 m hm hcard
    rw [filterIntersects_card_eq_interCount_add_one H hm (hnonempty m hm),
      filterIntersects_card_eq_interCount_add_one H hx (hnonempty x hx)] at hz
    omega
  · intro h
    refine ⟨h.1, ?_⟩
    intro m hm hcard
    have hz := h.2 m hm hcard
    rw [filterIntersects_card_eq_interCount_add_one H hm (hnonempty m hm),
      filterIntersects_card_eq_interCount_add_one H hx (hnonempty x hx)]
    omega

/-- Inverse direction for scan-step orbit transport. -/
theorem map_symm_map_eq_id (e : Fin 13 ≃ Fin 13) (x : Finset (Fin 13)) :
    (x.map e.toEmbedding).map e.symm.toEmbedding = x := by
  ext v
  simp

theorem img_symm_img_eq_id (e : Fin 13 ≃ Fin 13) (F : Finset (Finset (Fin 13))) :
    img e.symm (img e F) = F := by
  apply Finset.ext
  intro x
  simp only [img, Finset.mem_image]
  constructor
  · intro hx
    rcases hx with ⟨y, hy, hyx⟩
    rcases hy with ⟨z, hz, rfl⟩
    rw [map_symm_map_eq_id] at hyx
    rw [hyx] at hz
    exact hz
  · intro hx
    refine ⟨x.map e.toEmbedding, ⟨x, hx, rfl⟩, ?_⟩
    exact map_symm_map_eq_id e x

theorem eq_img_symm_of_eq_img {e : Fin 13 ≃ Fin 13}
    {child representative : Finset (Finset (Fin 13))}
    (h : representative = img e child) :
    child = img e.symm representative := by
  rw [h]
  exact (img_symm_img_eq_id e child).symm

#print axioms filterIntersects_card_eq_interCount_add_one
#print axioms maximalSI_iff_filterIntersects
#print axioms eq_img_symm_of_eq_img

end L3EndpointAdapters
