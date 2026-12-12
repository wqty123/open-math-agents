import E19m.CatalogIndexReflection
import Mathlib.Tactic

open Finset E19Atomic E19AtomicMask E19Sat
open E19CatalogIndexReflection

namespace E19RowIndicesBridge

/-- Convert an explicit encoded row into catalog positions. -/
def indicesOfRow (candL bs : List ℕ) : List ℕ :=
  bs.map fun b => candL.idxOf b

theorem getD_idxOf_of_mem {candL : List ℕ} {b : ℕ} (hb : b ∈ candL) :
    candL.getD (candL.idxOf b) 0 = b := by
  have hlt : candL.idxOf b < candL.length := List.idxOf_lt_length_of_mem hb
  rw [List.getD_eq_getElem candL 0 hlt]
  exact List.getElem_idxOf hlt

theorem indicesOfRow_in_range {candL bs : List ℕ}
    (hall : ∀ b ∈ bs, b ∈ candL) :
    indicesInRange candL (indicesOfRow candL bs) = true := by
  rw [indicesInRange_true_iff]
  intro i hi
  unfold indicesOfRow at hi
  rw [List.mem_map] at hi
  rcases hi with ⟨b,hb,rfl⟩
  exact List.idxOf_lt_length_of_mem (hall b hb)

theorem map_getD_indicesOfRow {candL bs : List ℕ}
    (hall : ∀ b ∈ bs, b ∈ candL) :
    (indicesOfRow candL bs).map (fun a => candL.getD a 0) = bs := by
  unfold indicesOfRow
  rw [List.map_map]
  conv_rhs => rw [← List.map_id bs]
  apply List.map_congr_left
  intro b hb
  exact getD_idxOf_of_mem (hall b hb)

theorem blocksOf_indicesOfRow {core candL bs : List ℕ}
    (hall : ∀ b ∈ bs, b ∈ candL) :
    blocksOf core candL (indicesOfRow candL bs) = core ++ bs := by
  unfold blocksOf
  rw [map_getD_indicesOfRow hall]

theorem stateOf_indicesOfRow {core candL bs : List ℕ}
    (hall : ∀ b ∈ bs, b ∈ candL) :
    stateOf core candL (indicesOfRow candL bs) =
      (core ++ bs).toFinset.image (decode 13) := by
  unfold stateOf
  rw [blocksOf_indicesOfRow hall]

theorem stateOf_indicesOfRow_core_nil {candL bs : List ℕ}
    (hall : ∀ b ∈ bs, b ∈ candL) :
    stateOf [] candL (indicesOfRow candL bs) =
      bs.toFinset.image (decode 13) := by
  rw [stateOf_indicesOfRow hall]
  simp


theorem scanNodeValid_indicesOfRow_core_nil {candL bs : List ℕ}
    (hvalid : E19ValidBlocksBitsReflection.validBlocksBits bs = true)
    (hall : ∀ b ∈ bs, b ∈ candL) :
    scanNodeValid [] candL (indicesOfRow candL bs) = true := by
  unfold scanNodeValid
  rw [Bool.and_eq_true]
  constructor
  · exact indicesOfRow_in_range hall
  · rw [blocksOf_indicesOfRow (core := []) hall]
    simpa using hvalid

#print axioms scanNodeValid_indicesOfRow_core_nil

#print axioms indicesOfRow_in_range
#print axioms blocksOf_indicesOfRow
#print axioms stateOf_indicesOfRow_core_nil

end E19RowIndicesBridge
