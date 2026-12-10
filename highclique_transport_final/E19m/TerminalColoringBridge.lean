import E19m.AnchoredReachability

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


theorem terminalCertificateColoring_of_image
    (F : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13)
    (hcol : TerminalCertificateColoring (F.image (Finset.map e.toEmbedding))) :
    TerminalCertificateColoring F := by
  exact AnchoredInduction.transport_colored_state F e hcol

theorem image_map_symm_left
    (F : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13) :
    (F.image (Finset.map e.toEmbedding)).image (Finset.map e.symm.toEmbedding) = F := by
  ext A
  constructor
  · intro hA
    obtain ⟨B,hB,hBe⟩ := Finset.mem_image.mp hA
    obtain ⟨C,hC,hCe⟩ := Finset.mem_image.mp hB
    subst A
    subst B
    have hmaps : ∀ x : Fin 13, e.symm (e x) = x := by intro x; simp
    have hCmap : (C.map e.toEmbedding).map e.symm.toEmbedding = C := by
      ext x
      simp [Finset.mem_map]
    rw [hCmap] at *
    exact hC
  · intro hA
    apply Finset.mem_image.mpr
    refine ⟨A.map e.toEmbedding, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨A,hA,rfl⟩
    · ext x
      simp [Finset.mem_map]

theorem terminalCertificateColoring_image_of_source
    (F : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13)
    (hcol : TerminalCertificateColoring F) :
    TerminalCertificateColoring (F.image (Finset.map e.toEmbedding)) := by
  let G := F.image (Finset.map e.toEmbedding)
  have himage : G.image (Finset.map e.symm.toEmbedding) = F := by
    dsimp [G]
    exact image_map_symm_left F e
  have hpull : TerminalCertificateColoring G :=
    terminalCertificateColoring_of_image G e.symm (by rwa [himage])
  exact hpull


/-- Combined final interface: if the actual large family is the vertex-permutation image of a
certified anchored terminal family, then the ambient exact cover has the required proper
colouring. -/
theorem coverProperColoring_of_terminalCertificate_image
    (L Hlarge W : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13)
    (himage : Hlarge = W.image (Finset.map e.toEmbedding))
    (hHlarge : Hlarge = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcertW : TerminalCertificateColoring W) :
    CoverProperColoring L := by
  have hcertH : TerminalCertificateColoring Hlarge := by
    rw [himage]
    exact terminalCertificateColoring_image_of_source W e hcertW
  exact coverProperColoring_of_terminalCertificate L Hlarge hHlarge hsize hlin hcertH



theorem support_image_perm_eq_map
    (F : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13) :
    (F.image (Finset.map e.toEmbedding)).biUnion id =
      (F.biUnion id).map e.toEmbedding := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨A,hA,hxA⟩ := hx
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
    have hxA2 : x ∈ B.map e.toEmbedding := hxA
    rw [Finset.mem_map] at hxA2
    obtain ⟨y,hyB,rfl⟩ := hxA2
    apply Finset.mem_map.mpr
    exact ⟨y, Finset.mem_biUnion.mpr ⟨B,hB,hyB⟩, rfl⟩
  · intro hx
    rw [Finset.mem_map] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rw [Finset.mem_biUnion] at hy
    obtain ⟨B,hB,hyB⟩ := hy
    rw [Finset.mem_biUnion]
    refine ⟨B.map e.toEmbedding, Finset.mem_image.mpr ⟨B,hB,rfl⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨y,hyB,rfl⟩

theorem card_support_image_perm
    (F : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13) :
    ((F.image (Finset.map e.toEmbedding)).biUnion id).card =
      (F.biUnion id).card := by
  rw [support_image_perm_eq_map, Finset.card_map]

/-- Final integration step: if an enumeration state is exactly the vertex-permutation image of
the actual large family and that enumerated state has a terminal certificate colouring, then the
ambient exact cover is properly colourable in the precise OMA sense. -/
theorem coverProperColoring_of_enumerated_terminal_certificate
    {ι : Type*} (states : ι → Finset (Finset (Fin 13)))
    (L Hlarge : Finset (Finset (Fin 13))) (i : ι) (e : Fin 13 ≃ Fin 13)
    (hrep : states i = Hlarge.image (Finset.map e.toEmbedding))
    (hHlarge : Hlarge = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hterm : TerminalCertificateColoring (states i)) :
    CoverProperColoring L := by
  have himagecert : TerminalCertificateColoring (Hlarge.image (Finset.map e.toEmbedding)) := by
    rwa [← hrep]
  have hcertH : TerminalCertificateColoring Hlarge :=
    terminalCertificateColoring_of_image Hlarge e himagecert
  exact coverProperColoring_of_terminalCertificate L Hlarge hHlarge hsize hlin hcertH

#print axioms E19TerminalColoringBridge.coverProperColoring_of_terminalCertificate
#print axioms E19TerminalColoringBridge.terminalCertificateColoring_of_image
#print axioms E19TerminalColoringBridge.terminalCertificateColoring_image_of_source

#print axioms E19TerminalColoringBridge.coverProperColoring_of_terminalCertificate_image
#print axioms E19TerminalColoringBridge.card_support_image_perm
#print axioms E19TerminalColoringBridge.coverProperColoring_of_enumerated_terminal_certificate

end E19TerminalColoringBridge
