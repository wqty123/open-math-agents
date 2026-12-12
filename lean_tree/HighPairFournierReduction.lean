import HighPairListEdgeColorReduction

/-!
# Fournier reduction for r2 pair-edge list coloring

The five low colors `0,...,4` may be needed only on a small partial matching decomposition.
Once those edges are removed, the eight high colors `5,...,12` are universally available.
This file reduces the pair-edge list-coloring problem to a residual graph edge-coloring of
Fournier type.  The Fournier theorem itself is already formalized elsewhere in the Erdos19
development; here it is abstracted as `hfourier` so the combinatorial reduction can be audited
independently.
-/

namespace HighPairFournierReduction

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter
open LowcliqueCriticalOrHighPairDichotomy
open LowcliqueHighPairLocalCases
open HighPairR1R2Reduction
open HighPairEdgeColorReduction
open HighPairListEdgeColorReduction

/-- Residual pair edges after a partial low-color assignment. -/
def residualPairEdges (L : Finset (Finset (Fin 13)))
    (low : pairBlocks L → Option (Fin 5)) : Finset (Finset (Fin 13)) :=
  (pairBlocks L).filter fun E =>
    (if h : E ∈ pairBlocks L then low ⟨E,h⟩ else none).isNone

/-- A partial low-color assignment valid for the list problem: each low color class is a
matching, and no edge uses a color forbidden by an incident large block. -/
def LowMatchingCertificate (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5) (low : pairBlocks L → Option (Fin 5)) : Prop :=
  (∀ E : pairBlocks L, ∀ c : Fin 5, low E = some c →
      ∀ B : largeBlocks L, (E.1 ∩ B.1).Nonempty → c5 B ≠ c) ∧
    ∀ E F : pairBlocks L, E ≠ F → (E.1 ∩ F.1).Nonempty →
      ∀ c : Fin 5, low E = some c → low F ≠ some c

/-- Abstract form of the already-formalized Fournier edge-coloring theorem. -/
def FournierEdgeColoringTheorem : Prop :=
  ∀ E : Finset (Finset (Fin 13)),
    (∀ e ∈ E, e.card = 2) →
    (∀ v : Fin 13, (E.filter fun e => v ∈ e).card ≤ 8) →
    (∀ B : Finset (Fin 13),
      B ⊆ Finset.univ.filter (fun v => (E.filter fun e => v ∈ e).card = 8) →
      B.Nonempty →
      ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
    ∃ c : E → Fin 8,
      ∀ e₁ e₂ : E, e₁ ≠ e₂ → (e₁.1 ∩ e₂.1).Nonempty → c e₁ ≠ c e₂

theorem pairListColoring_of_lowMatching_fourier
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5)
    (low : pairBlocks L → Option (Fin 5))
    (hlow : LowMatchingCertificate L c5 low)
    (hdeg : ∀ v : Fin 13,
      ((residualPairEdges L low).filter fun e => v ∈ e).card ≤ 8)
    (hforest : ∀ B : Finset (Fin 13),
      B ⊆ Finset.univ.filter (fun v =>
        ((residualPairEdges L low).filter fun e => v ∈ e).card = 8) →
      B.Nonempty →
      ∃ x ∈ B, ((residualPairEdges L low).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hfourier : FournierEdgeColoringTheorem) :
    ∃ cp : pairBlocks L → Fin 13, PairEdgeListColoring L c5 cp := by
  classical
  let R : Finset (Finset (Fin 13)) := residualPairEdges L low
  have h2R : ∀ e ∈ R, e.card = 2 := by
    intro e he
    have hp : e ∈ pairBlocks L := (Finset.mem_filter.mp he).1
    exact (Finset.mem_filter.mp hp).2
  obtain ⟨ch,hch⟩ := hfourier R h2R hdeg hforest
  let chpair : pairBlocks L → Fin 8 := fun E =>
    if h : E.1 ∈ R then ch ⟨E.1,h⟩ else ⟨0, by norm_num⟩
  let cp : pairBlocks L → Fin 13 := fun E =>
    match low E with
    | some c => largePalette c
    | none => pairPalette (chpair E)
  refine ⟨cp, ?_, ?_⟩
  · intro A B hne hinter
    cases hA : low A <;> cases hB : low B
    case none.none =>
      have hAmem : A.1 ∈ R := by
        dsimp [R, residualPairEdges]
        rw [Finset.mem_filter]
        refine ⟨A.2, ?_⟩
        rw [dif_pos A.2]
        simpa [hA]
      have hBmem : B.1 ∈ R := by
        dsimp [R, residualPairEdges]
        rw [Finset.mem_filter]
        refine ⟨B.2, ?_⟩
        rw [dif_pos B.2]
        simpa [hB]
      have hneR : (⟨A.1,hAmem⟩ : R) ≠ ⟨B.1,hBmem⟩ := by
        intro h
        exact hne (Subtype.ext (congrArg (fun z : R => z.1) h))
      have base : ch ⟨A.1,hAmem⟩ ≠ ch ⟨B.1,hBmem⟩ :=
        hch ⟨A.1,hAmem⟩ ⟨B.1,hBmem⟩ hneR hinter
      have hcA : chpair A = ch ⟨A.1,hAmem⟩ := by
        simp [chpair, hAmem]
      have hcB : chpair B = ch ⟨B.1,hBmem⟩ := by
        simp [chpair, hBmem]
      intro heq
      apply base
      apply Fin.ext
      have heqAB : pairPalette (chpair A) = pairPalette (chpair B) := by
        simpa [cp, hA, hB] using heq
      rw [hcA, hcB] at heqAB
      have hv := congrArg Fin.val heqAB
      simp [pairPalette] at hv
      omega
    case none.some cB =>
      intro heq
      have hv := congrArg Fin.val heq
      simp [cp, hA, hB, largePalette, pairPalette] at hv
      omega
    case some.none cA =>
      intro heq
      have hv := congrArg Fin.val heq
      simp [cp, hA, hB, largePalette, pairPalette] at hv
      omega
    case some.some cA cB =>
      intro heq
      have hv := congrArg Fin.val heq
      simp [cp, hA, hB, largePalette] at hv
      have hc : cA = cB := Fin.ext hv
      subst cB
      exact (hlow.2 A B hne hinter cA hA) hB
  · intro E B hinter
    cases hE : low E with
    | some c =>
        intro heq
        have hv := congrArg Fin.val heq
        simp [cp, hE, largePalette] at hv
        have hc : c5 B = c := Fin.ext hv.symm
        exact hlow.1 E c hE B hinter hc
    | none =>
        intro heq
        have hv := congrArg Fin.val heq
        simp [cp, hE, largePalette, pairPalette] at hv
        omega

#print axioms pairListColoring_of_lowMatching_fourier

end HighPairFournierReduction
