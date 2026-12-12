import FiniteH4ExactLeafInterface

/-!
# Split-coloring interface for finite dense H4

Hindman's split-coloring framework gives a single uniform finite endpoint for the dense H4
leaf.  Positions are labelled `1,...,13` and colours `0,...,12`.  A line is split when it
either lies strictly above its colour or ends at or below it.  Unlike round-robin or internal
factorization certificates, a split colouring colours the whole completed linear space at
once, including the implicit pair lines.
-/

namespace FiniteH4SplitColoringInterface

open Finset
open scoped Classical
open FiniteH4ExactLeafInterface
open FiniteH4MasterIntegration

/-- Position of a vertex under a vertex permutation, using Hindman's labels `1,...,13`. -/
def splitPos (π : Fin 13 ≃ Fin 13) (x : Fin 13) : ℕ := (π x).val + 1

/-- A proper split colouring of a complete block family. -/
def IsSplitColoring13 (L : Finset (Finset (Fin 13)))
    (π : Fin 13 ≃ Fin 13) (c : Finset (Fin 13) → ℕ) : Prop :=
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∧
  (∀ A ∈ L, c A < 13) ∧
  ∀ A ∈ L,
    (∀ x ∈ A, c A < splitPos π x) ∨
      (∀ x ∈ A, splitPos π x ≤ c A)

/-- Uniform finite endpoint: every exact dense H4 input has a split colouring in some vertex
labelling. -/
def ExactH4SplitColoringEndpoint : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    ExactH4Input L →
    ∃ π : Fin 13 ≃ Fin 13, ∃ c : Finset (Fin 13) → ℕ, IsSplitColoring13 L π c

/-- A split colouring is in particular the required proper block colouring. -/
theorem exists_proper_coloring_of_splitColoring
    (L : Finset (Finset (Fin 13)))
    {π : Fin 13 ≃ Fin 13} {c : Finset (Fin 13) → ℕ}
    (h : IsSplitColoring13 L π c) :
    ∃ cl : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → cl A ≠ cl B := by
  classical
  obtain ⟨hproper, hbound, hsplit⟩ := h
  refine ⟨fun A => ⟨c A.val, hbound A.val A.property⟩, ?_⟩
  intro A B hne hmeet
  have hneq := hproper A.val A.property B.val B.property
    (by intro hsub; exact hne (Subtype.ext hsub)) hmeet
  intro heq
  exact hneq (congrArg Fin.val heq)

/-- The uniform split-coloring endpoint closes the exact finite dense H4 leaf directly. -/
theorem finiteDenseH4_of_exactH4SplitColoringEndpoint
    (hsplit : ExactH4SplitColoringEndpoint) :
    FiniteDenseH4 := by
  intro L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  obtain ⟨π, c, hc⟩ := hsplit L
    ⟨hsize, hmax5, hlin, hcov, hcard55, hm6, hm11, hsupport12, hcore, hpairdeg4, hnosharp⟩
  exact exists_proper_coloring_of_splitColoring L hc

#print axioms exists_proper_coloring_of_splitColoring
#print axioms finiteDenseH4_of_exactH4SplitColoringEndpoint

end FiniteH4SplitColoringInterface
