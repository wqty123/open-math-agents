import Mathlib

/-!
Bridge from terminal large/pair-edge colourings to the exact Left-to-Solve colouring predicate.

The finite certificates colour a slightly larger universe: all selected large blocks plus every
pair edge that is linear against them.  Since every block of the ambient exact cover is itself
either large or such a pair edge, the terminal colouring restricts directly to the required
proper colouring of the cover.
-/

namespace E19TerminalColoringBridge

open Finset

def eligibleLike (F : Finset (Finset (Fin 13))) (A : Finset (Fin 13)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

def TerminalCertificateColoring (F : Finset (Finset (Fin 13))) : Prop :=
  ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
    eligibleLike F A → eligibleLike F B → A ≠ B →
    (A ∩ B).Nonempty → c A ≠ c B

def CoverProperColoring (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B →
    (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem cover_block_eligible
    (L Hlarge : Finset (Finset (Fin 13)))
    (hHlarge : Hlarge = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (a : Finset (Fin 13)) (ha : a ∈ L) :
    eligibleLike Hlarge a := by
  by_cases h2 : a.card = 2
  · refine Or.inr ⟨h2, ?_⟩
    intro U hU
    have hUL : U ∈ L := by
      rw [hHlarge, Finset.mem_filter] at hU
      exact hU.1
    have hUlarge : 3 ≤ U.card := by
      rw [hHlarge, Finset.mem_filter] at hU
      exact hU.2
    have hne : a ≠ U := by
      intro hEq
      rw [← hEq] at hUlarge
      rw [h2] at hUlarge
      omega
    exact hlin a ha U hUL hne
  · have h3 : 3 ≤ a.card := by
      have h2le := hsize a ha
      omega
    exact Or.inl (by
      rw [hHlarge, Finset.mem_filter]
      exact ⟨ha,h3⟩)

theorem coverProperColoring_of_terminalCertificate
    (L Hlarge : Finset (Finset (Fin 13)))
    (hHlarge : Hlarge = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcert : TerminalCertificateColoring Hlarge) :
    CoverProperColoring L := by
  obtain ⟨c0,hc0⟩ := hcert
  refine ⟨fun A => c0 A.val, ?_⟩
  intro A B hne hmeet
  apply hc0
  · exact cover_block_eligible L Hlarge hHlarge hsize hlin A.val A.property
  · exact cover_block_eligible L Hlarge hHlarge hsize hlin B.val B.property
  · intro hEq
    apply hne
    exact Subtype.ext hEq
  · exact hmeet

#print axioms E19TerminalColoringBridge.coverProperColoring_of_terminalCertificate

end E19TerminalColoringBridge
