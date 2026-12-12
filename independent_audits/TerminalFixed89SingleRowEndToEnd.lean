import TerminalFixed89CompleteBlocksBridge

namespace TerminalFixed89SingleRowEndToEnd

open TerminalBP TerminalObjectColor TerminalCompleteBlocksReflection E19TerminalColoringBridge E19AtomicMask E19Split

def rowsSingle : List (List Nat) := [[1,1,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0]]
def colorsSingle : List (List Nat) := [[0,1,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[1,0,0,0],[0,1,0,0],[1,1,0,0],[0,0,1,0],[1,0,1,0],[0,1,1,0],[1,1,1,0],[0,0,0,1],[1,0,0,1],[0,1,0,1],[1,1,0,1],[0,0,1,1],[1,1,0,0],[0,0,1,0],[1,0,1,0],[0,1,1,0],[1,1,1,0],[0,0,0,1],[1,0,0,1],[0,1,0,1],[1,1,0,1],[0,0,1,1],[0,0,0,0],[1,0,1,0],[0,1,1,0],[1,1,1,0],[0,0,0,1],[1,0,0,1],[0,1,0,1],[1,1,0,1],[0,0,1,1],[0,0,0,0],[1,0,0,0],[1,1,1,0],[0,0,0,1],[1,0,0,1],[0,1,0,1],[1,1,0,1],[0,0,1,1],[0,0,0,0],[1,0,0,0],[0,1,0,0],[1,0,0,1],[0,1,0,1],[1,1,0,1],[0,0,1,1],[0,0,0,0],[1,0,0,0],[0,1,0,0],[1,1,0,0],[1,1,0,1],[0,0,1,1],[0,0,0,0],[1,0,0,0],[0,1,0,0],[1,1,0,0],[0,0,1,0],[0,0,0,0],[1,0,0,0],[0,1,0,0],[1,1,0,0],[0,0,1,0],[1,0,1,0],[0,1,0,0],[1,1,0,0],[0,0,1,0],[1,0,1,0],[0,1,1,0],[0,0,1,0],[1,0,1,0],[0,1,1,0],[1,1,1,0],[0,1,1,0],[1,1,1,0],[0,0,0,1],[0,0,0,1],[1,0,0,1],[0,1,0,1]]

theorem rowsSingle_shape : ∀ i < 11, (rowAt rowsSingle i).length = 13 := by
  intro i hi
  interval_cases i <;> decide +kernel

theorem rowsSingle_family :
    (rowFamily11 rowsSingle 0).erase ∅ = ([7] : List Nat).toFinset.image (decode 13) := by
  decide +kernel

theorem rowsSingle_big :
    ∀ A ∈ (rowFamily11 rowsSingle 0).erase ∅, A.card ≠ 2 := by
  intro A hA
  rw [rowsSingle_family] at hA
  simp at hA
  subst A
  decide +kernel

theorem valid89pair_single : valid89pair 1 rowsSingle colorsSingle = true := by
  decide +kernel

theorem properColoring_completeBlocks_single :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 ([7] : List Nat)).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 ([7] : List Nat)).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  exact TerminalFixed89CompleteBlocksBridge.properColoring_completeBlocks_of_valid89pair_rowFamily
    (full:=1) (lane:=0) (rows:=rowsSingle) (colors:=colorsSingle) (large:=[7])
    valid89pair_single (by decide +kernel) rowsSingle_shape rowsSingle_big rowsSingle_family

#print axioms TerminalFixed89SingleRowEndToEnd.properColoring_completeBlocks_single

end TerminalFixed89SingleRowEndToEnd
