import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
Generic count-alignment theorem used by scan no-omission.

If every witness candidate belongs to a finite passing set, the witness candidates are
distinct, and there are exactly as many witnesses as passing candidates, then every
passing candidate has a witness.  This isolates the only combinatorial fact needed for
count-aligned edge streams; it contains no scan- or catalog-specific assumptions.
-/

namespace WitnessCountCoverage

theorem mem_witness_of_count_aligned {α β : Type} [DecidableEq α] [DecidableEq β]
    (passing : Finset α) (ws : List β) (candOf : β → α)
    (hsub : ∀ w ∈ ws, candOf w ∈ passing)
    (hnd : (ws.map candOf).Nodup)
    (hcount : ws.length = passing.card) :
    ∀ c ∈ passing, ∃ w ∈ ws, candOf w = c := by
  have hsubset : (ws.map candOf).toFinset ⊆ passing := by
    intro c hc
    rw [List.mem_toFinset] at hc
    rcases List.mem_map.mp hc with ⟨w, hw, rfl⟩
    exact hsub w hw
  have hcardle : passing.card ≤ (ws.map candOf).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hcount]
  have heqset : (ws.map candOf).toFinset = passing :=
    Finset.eq_of_subset_of_card_le hsubset hcardle
  intro c hc
  have hcw : c ∈ (ws.map candOf).toFinset := by
    rw [heqset]
    exact hc
  rw [List.mem_toFinset] at hcw
  rcases List.mem_map.mp hcw with ⟨w, hw, hweq⟩
  exact ⟨w, hw, hweq⟩

#print axioms WitnessCountCoverage.mem_witness_of_count_aligned

end WitnessCountCoverage
