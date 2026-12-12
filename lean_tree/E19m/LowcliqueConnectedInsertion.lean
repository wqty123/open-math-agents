import E19m.LowcliqueForwardReflection

/-!
# Connected insertion orders for lowclique critical cores

A vertex-critical intersection graph is connected in the separation sense.  Hence every
nonempty prefix can be extended one crossing block at a time so that every prefix remains
connected.  This is the missing positive justification for the generator's connectedness
prune: it does not rely on a particular breadth-first implementation or on mathlib graph
connectivity API.
-/

namespace LowcliqueConnectedInsertion

open Finset
open scoped Classical
open E19Sat
open E19E2E
open E19LowcliqueForwardReflection

/-- Separation-style connectedness of a block intersection family: every nonempty proper
subfamily has at least one intersection edge crossing to its complement. -/
def SeparationConnected (F : Fam) : Prop :=
  ∀ S : Fam, S ⊆ F → S.Nonempty → S ≠ F →
    ∃ A ∈ S, ∃ B ∈ F \ S, (A ∩ B).Nonempty

/-- No intersection edge crosses two families of blocks. -/
def NoCrossing (S D : Fam) : Prop :=
  ∀ A ∈ S, ∀ B ∈ D, A ∩ B = ∅

theorem colorable_union_of_noCrossing {S D : Fam}
    (hno : NoCrossing S D) :
    ColorableK S 5 → ColorableK D 5 → ColorableK (S ∪ D) 5 := by
  classical
  rintro ⟨cs, hs⟩ ⟨cd, hd⟩
  have memD_of_mem_union {X : Finset (Fin 13)} (hX : X ∈ S ∪ D) (hXS : X ∉ S) : X ∈ D := by
    rcases Finset.mem_union.mp hX with h | h
    · exact False.elim (hXS h)
    · exact h
  let c : ↥(S ∪ D) → Fin 5 := fun X =>
    if hXS : X.1 ∈ S then cs ⟨X.1, hXS⟩ else cd ⟨X.1, memD_of_mem_union X.2 hXS⟩
  refine ⟨c, ?_⟩
  intro X Y hne hinter
  by_cases hXS : X.1 ∈ S <;> by_cases hYS : Y.1 ∈ S
  · have hneS : (⟨X.1, hXS⟩ : S) ≠ ⟨Y.1, hYS⟩ := by
      intro h
      exact hne (Subtype.ext (congrArg (fun z : S => z.1) h))
    have base := hs ⟨X.1, hXS⟩ ⟨Y.1, hYS⟩ hneS hinter
    dsimp [c]
    rw [dif_pos hXS, dif_pos hYS]
    exact base
  · have hYD : Y.1 ∈ D := memD_of_mem_union Y.2 hYS
    obtain ⟨z, hz⟩ := hinter
    have hempty := hno X.1 hXS Y.1 hYD
    rw [hempty] at hz
    simp at hz
  · have hXD : X.1 ∈ D := memD_of_mem_union X.2 hXS
    obtain ⟨z, hz⟩ := hinter
    have hempty := hno Y.1 hYS X.1 hXD
    rw [Finset.inter_comm, hempty] at hz
    simp at hz
  · have hXD : X.1 ∈ D := memD_of_mem_union X.2 hXS
    have hYD : Y.1 ∈ D := memD_of_mem_union Y.2 hYS
    have hneD : (⟨X.1, hXD⟩ : D) ≠ ⟨Y.1, hYD⟩ := by
      intro h
      exact hne (Subtype.ext (congrArg (fun z : D => z.1) h))
    have base := hd ⟨X.1, hXD⟩ ⟨Y.1, hYD⟩ hneD hinter
    dsimp [c]
    rw [dif_neg hXS, dif_neg hYS]
    exact base

/-- Vertex-critical intersection families are connected.  Otherwise the two sides of a
separation are proper subfamilies, hence five-colorable by criticality, and their disjoint
union would be five-colorable. -/
theorem separationConnected_of_vertexCritical6 {F : Fam}
    (hcrit : VertexCritical6 F) : SeparationConnected F := by
  classical
  intro S hSF hSne hSproper
  by_contra hnoex
  push Not at hnoex
  have hDne : (F \ S).Nonempty := by
    by_cases hempty : F \ S = ∅
    · exfalso
      apply hSproper
      apply Finset.eq_of_subset_of_card_le hSF
      apply Finset.card_le_card
      intro A hAF
      by_contra hAS
      have hAcomp : A ∈ F \ S := Finset.mem_sdiff.mpr ⟨hAF, hAS⟩
      rw [hempty] at hAcomp
      simp at hAcomp
    · exact Finset.nonempty_iff_ne_empty.mpr hempty
  have hno : NoCrossing S (F \ S) := by
    intro A hA B hB
    exact hnoex A hA B hB
  have hcolorS : ColorableK S 5 := by
    obtain ⟨z, hzD⟩ := hDne
    have hzF : z ∈ F := (Finset.mem_sdiff.mp hzD).1
    have hsub : S ⊆ F.erase z := by
      intro A hA
      have hzS : z ∉ S := (Finset.mem_sdiff.mp hzD).2
      exact Finset.mem_erase.mpr ⟨fun h => hzS (h ▸ hA), hSF hA⟩
    exact colorable_subset hsub (hcrit.2 z hzF)
  have hcolorD : ColorableK (F \ S) 5 := by
    obtain ⟨z, hzS⟩ := hSne
    have hzF : z ∈ F := hSF hzS
    have hsub : F \ S ⊆ F.erase z := by
      intro A hA
      have hznotmem : z ∉ F \ S := by
        intro hz
        exact (Finset.mem_sdiff.mp hz).2 hzS
      exact Finset.mem_erase.mpr ⟨fun h => hznotmem (h ▸ hA), (Finset.mem_sdiff.mp hA).1⟩
    exact colorable_subset hsub (hcrit.2 z hzF)
  have hcolorUnion : ColorableK (S ∪ (F \ S)) 5 :=
    colorable_union_of_noCrossing hno hcolorS hcolorD
  have hunion : S ∪ (F \ S) = F := by
    ext A
    by_cases hA : A ∈ S
    · simp [hA, hSF hA]
    · simp [hA]
  rw [hunion] at hcolorUnion
  exact hcrit.1 hcolorUnion

/-- A singleton family is separation-connected vacuously. -/
theorem separationConnected_singleton (A : Finset (Fin 13)) : SeparationConnected {A} := by
  intro S hSS hSne hSproper
  have hS : S = {A} := by
    apply Finset.eq_of_subset_of_card_le hSS
    have hcardle : S.card ≤ 1 := (Finset.card_le_card hSS).trans (by simp)
    have hcardpos : 0 < S.card := Finset.card_pos.mpr hSne
    have hcard : S.card = 1 := by omega
    rw [hcard]
    simp
  exact False.elim (hSproper hS)

/-- Adding a block adjacent across the boundary preserves separation-connectedness. -/
theorem separationConnected_insert_of_crossing {W : Fam} {B X : Finset (Fin 13)}
    (hWconn : SeparationConnected W) (hB : B ∉ W) (hX : X ∈ W)
    (hcross : (X ∩ B).Nonempty) :
    SeparationConnected (insert B W) := by
  classical
  intro S hSsub hSne hSproper
  by_cases hBS : B ∈ S
  · by_cases honly : S = {B}
    · refine ⟨B, by rw [honly]; simp, X, ?_, by simpa [Finset.inter_comm] using hcross⟩
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_insert_of_mem hX, ?_⟩
      rw [honly]
      simp
      intro hXB
      subst X
      exact hB hX
    · have hSWne : (S.erase B).Nonempty := by
        apply Finset.nonempty_iff_ne_empty.mpr
        intro he
        apply honly
        ext A
        constructor
        · intro hA
          by_cases hAB : A = B
          · subst A
            simp
          · have : A ∈ S.erase B := Finset.mem_erase.mpr ⟨hAB, hA⟩
            rw [he] at this
            simp at this
        · intro hA
          simp at hA
          subst A
          exact hBS
      by_cases hSWall : S.erase B = W
      · have hSall : S = insert B W := by
          calc S = insert B (S.erase B) := by
                exact (Finset.insert_erase hBS).symm
            _ = insert B W := by rw [hSWall]
        exact False.elim (hSproper hSall)
      · have hSWsub : S.erase B ⊆ W := by
          intro A hA
          have hAS : A ∈ S := (Finset.mem_erase.mp hA).2
          have hAinsert : A ∈ insert B W := hSsub hAS
          rcases Finset.mem_insert.mp hAinsert with hAB | hAW
          · subst A
            exact False.elim ((Finset.mem_erase.mp hA).1 rfl)
          · exact hAW
        have hconn := hWconn (S.erase B) hSWsub hSWne hSWall
        rcases hconn with ⟨A, hA, C, hC, hAC⟩
        refine ⟨A, (Finset.mem_erase.mp hA).2, C, ?_, hAC⟩
        rw [Finset.mem_sdiff] at hC ⊢
        have hCW : C ∈ W := hC.1
        have hCneB : C ≠ B := by
          intro hCB
          subst C
          exact hB hCW
        have hCnotS : C ∉ S := by
          intro hCS
          exact hC.2 (Finset.mem_erase.mpr ⟨hCneB, hCS⟩)
        exact ⟨Finset.mem_insert_of_mem hCW, hCnotS⟩
  · have hSW : S ⊆ W := by
      intro A hA
      have hAi := hSsub hA
      rcases Finset.mem_insert.mp hAi with hAB | hAW
      · subst A
        exact False.elim (hBS hA)
      · exact hAW
    by_cases hSeq : S = W
    · refine ⟨X, ?_, B, ?_, hcross⟩
      · rw [hSeq]
        exact hX
      · rw [Finset.mem_sdiff]
        exact ⟨Finset.mem_insert_self B W, by rw [hSeq]; exact hB⟩
    · have hconn := hWconn S hSW hSne hSeq
      rcases hconn with ⟨A, hA, C, hC, hAC⟩
      refine ⟨A, hA, C, ?_, hAC⟩
      rw [Finset.mem_sdiff] at hC ⊢
      exact ⟨Finset.mem_insert_of_mem hC.1, hC.2⟩

/-- Combined viability predicate used by the generator: semantic smart viability plus
separation-connectedness of every insertion prefix. -/
def ConnectedSmartViable (W : Fam) : Prop :=
  SeparationConnected W ∧ smartViableSemantic W

theorem connectedSmartViable_of_critical_completion {W H : Fam}
    (hWconn : SeparationConnected W) (hWH : W ⊆ H)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hcost : costF H ≤ 23) (hdepth : H.card ≤ 11)
    (hcrit : VertexCritical6 H) : ConnectedSmartViable W :=
  ⟨hWconn, smartViableSemantic_of_critical_completion hWH hsz hcost hdepth hcrit⟩

/-- Auxiliary cardinality induction extending a connected insertion path to the whole
critical completion. -/
theorem buildPath_connected_extension_aux
    (H : Fam) (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hcost : costF H ≤ 23) (hdepth : H.card ≤ 11)
    (hcrit : VertexCritical6 H) (hHconn : SeparationConnected H) :
    ∀ n : ℕ, ∀ C W : Fam,
      (H \ W).card ≤ n → W ⊆ H → W.Nonempty → SeparationConnected W →
      BuildPathFrom ConnectedSmartViable C W →
      BuildPathFrom ConnectedSmartViable C H := by
  intro n
  induction n with
  | zero =>
      intro C W hrem hWH hWne hWconn hpath
      have hrem0 : H \ W = ∅ := by
        rw [← Finset.card_eq_zero]
        exact Nat.eq_zero_of_le_zero hrem
      have hHW : H ⊆ W := by
        intro A hA
        by_contra hAW
        have : A ∈ H \ W := Finset.mem_sdiff.mpr ⟨hA, hAW⟩
        rw [hrem0] at this
        simp at this
      have hEq : W = H := Finset.eq_of_subset_of_card_le hWH (Finset.card_le_card hHW)
      rwa [hEq] at hpath
  | succ n ih =>
      intro C W hrem hWH hWne hWconn hpath
      by_cases hdone : H \ W = ∅
      · have hHW : H ⊆ W := by
          intro A hA
          by_contra hAW
          have : A ∈ H \ W := Finset.mem_sdiff.mpr ⟨hA, hAW⟩
          rw [hdone] at this
          simp at this
        have hEq : W = H := Finset.eq_of_subset_of_card_le hWH (Finset.card_le_card hHW)
        rwa [hEq] at hpath
      · have hWproper : W ≠ H := by
          intro hEq
          rw [hEq] at hdone
          simp at hdone
        have hcross := hHconn W hWH hWne hWproper
        rcases hcross with ⟨X, hXW, B, hBdiff, hXB⟩
        have hBH : B ∈ H := (Finset.mem_sdiff.mp hBdiff).1
        have hBW : B ∉ W := (Finset.mem_sdiff.mp hBdiff).2
        have hinsconn : SeparationConnected (insert B W) :=
          separationConnected_insert_of_crossing hWconn hBW hXW hXB
        have hinsv : ConnectedSmartViable (insert B W) :=
          connectedSmartViable_of_critical_completion hinsconn
            (Finset.insert_subset hBH hWH) hsz hcost hdepth hcrit
        have hpathins : BuildPathFrom ConnectedSmartViable C (insert B W) :=
          BuildPathFrom.insert hpath hBW hinsv
        have hremins : (H \ insert B W).card ≤ n := by
          have hmem : B ∈ H \ W := Finset.mem_sdiff.mpr ⟨hBH, hBW⟩
          have hdec : (H \ insert B W).card + 1 = (H \ W).card := by
            have hsdiff : H \ insert B W = (H \ W).erase B := by
              ext A
              simp [Finset.mem_sdiff, Finset.mem_insert]
              tauto
            rw [hsdiff, Finset.card_erase_of_mem hmem]
            have hpos : 0 < (H \ W).card := Finset.card_pos.mpr ⟨B, hmem⟩
            omega
          omega
        exact ih C (insert B W) hremins (Finset.insert_subset hBH hWH)
          ⟨B, Finset.mem_insert_self B W⟩ hinsconn hpathins

/-- Every nonempty connected prefix of a vertex-critical completion can be extended in an
insertion order whose every prefix is connected and smart-viable. -/
theorem buildPath_connected_extension_of_critical_completion
    {C W H : Fam}
    (hWH : W ⊆ H)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hcost : costF H ≤ 23) (hdepth : H.card ≤ 11)
    (hcrit : VertexCritical6 H)
    (hWne : W.Nonempty) (hWconn : SeparationConnected W)
    (hpath : BuildPathFrom ConnectedSmartViable C W) :
    BuildPathFrom ConnectedSmartViable C H := by
  exact buildPath_connected_extension_aux H hsz hcost hdepth hcrit
    (separationConnected_of_vertexCritical6 hcrit)
    (H \ W).card C W (Nat.le_refl _) hWH hWne hWconn hpath

/-- A singleton seed inside a vertex-critical completion already admits a connected
smart-viable insertion path to the whole completion. -/
theorem buildPath_from_singleton_of_critical_completion
    {H : Fam} {A : Finset (Fin 13)}
    (hA : A ∈ H)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hcost : costF H ≤ 23) (hdepth : H.card ≤ 11)
    (hcrit : VertexCritical6 H) :
    BuildPathFrom ConnectedSmartViable {A} H := by
  have hconn1 : SeparationConnected {A} := separationConnected_singleton A
  have hv1 : ConnectedSmartViable {A} :=
    connectedSmartViable_of_critical_completion hconn1 (Finset.singleton_subset_iff.mpr hA)
      hsz hcost hdepth hcrit
  exact buildPath_connected_extension_of_critical_completion
    (Finset.singleton_subset_iff.mpr hA) hsz hcost hdepth hcrit
    ⟨A, Finset.mem_singleton_self A⟩ hconn1 (BuildPathFrom.root hv1)

/-- Intersection adjacency inside a block family. -/
def BlockAdjIn (F : Fam) (A B : Finset (Fin 13)) : Prop :=
  A ∈ F ∧ B ∈ F ∧ A ≠ B ∧ (A ∩ B).Nonempty

/-- Reachability-style connectedness of the induced block-intersection graph. -/
def ReachConnected (F : Fam) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, Relation.ReflTransGen (BlockAdjIn F) A B

/-- Any induced-intersection walk from a set to its complement crosses the boundary. -/
theorem exists_crossing_blockAdj_of_reach {F S : Fam}
    {A B : Finset (Fin 13)}
    (hpath : Relation.ReflTransGen (BlockAdjIn F) A B)
    (hA : A ∈ S) (hB : B ∉ S) :
    ∃ X ∈ S, ∃ Y ∈ F \ S, (X ∩ Y).Nonempty := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact False.elim (hB hA)
  | @head X Z hXZ hxz ih =>
      by_cases hZ : Z ∈ S
      · exact ih hZ
      · exact ⟨X, hA, Z, Finset.mem_sdiff.mpr ⟨hXZ.2.1, hZ⟩, hXZ.2.2.2⟩

/-- Reachability connectedness implies separation connectedness. -/
theorem separationConnected_of_reachConnected {F : Fam}
    (hconn : ReachConnected F) : SeparationConnected F := by
  intro S hSF hSne hSproper
  obtain ⟨A, hA⟩ := hSne
  have hDne : (F \ S).Nonempty := by
    by_cases hempty : F \ S = ∅
    · exfalso
      apply hSproper
      apply Finset.eq_of_subset_of_card_le hSF
      apply Finset.card_le_card
      intro X hXF
      by_contra hXS
      have hcomp : X ∈ F \ S := Finset.mem_sdiff.mpr ⟨hXF, hXS⟩
      rw [hempty] at hcomp
      simp at hcomp
    · exact Finset.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨B, hBdiff⟩ := hDne
  have hBF : B ∈ F := (Finset.mem_sdiff.mp hBdiff).1
  have hBS : B ∉ S := (Finset.mem_sdiff.mp hBdiff).2
  have hpath := hconn A (hSF hA) B hBF
  exact exists_crossing_blockAdj_of_reach hpath hA hBS

/-- Separation connectedness implies reachability connectedness: otherwise the reachable
component of `A` would be a nonempty proper subset with no crossing edge. -/
theorem reachConnected_of_separationConnected {F : Fam}
    (hconn : SeparationConnected F) : ReachConnected F := by
  classical
  intro A hA B hB
  by_contra hnot
  let S : Fam := F.filter fun X => Relation.ReflTransGen (BlockAdjIn F) A X
  have hSA : A ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨hA, Relation.ReflTransGen.refl⟩
  have hSsub : S ⊆ F := by
    intro X hX
    exact (Finset.mem_filter.mp hX).1
  have hSproper : S ≠ F := by
    intro hSFeq
    have hBS : B ∈ S := by
      rw [hSFeq]
      exact hB
    exact hnot (Finset.mem_filter.mp hBS).2
  have hcross := hconn S hSsub ⟨A, hSA⟩ hSproper
  rcases hcross with ⟨X, hXS, Y, hYdiff, hXY⟩
  have hXreach : Relation.ReflTransGen (BlockAdjIn F) A X :=
    (Finset.mem_filter.mp hXS).2
  have hXF : X ∈ F := hSsub hXS
  have hYF : Y ∈ F := (Finset.mem_sdiff.mp hYdiff).1
  have hYS : Y ∉ S := (Finset.mem_sdiff.mp hYdiff).2
  have hXYadj : BlockAdjIn F X Y := by
    refine ⟨hXF, hYF, ?_, hXY⟩
    intro hEq
    subst Y
    exact hYS hXS
  have hYreach : Relation.ReflTransGen (BlockAdjIn F) A Y :=
    Relation.ReflTransGen.tail hXreach hXYadj
  exact hYS (Finset.mem_filter.mpr ⟨hYF, hYreach⟩)

theorem separationConnected_iff_reachConnected (F : Fam) :
    SeparationConnected F ↔ ReachConnected F :=
  ⟨reachConnected_of_separationConnected, separationConnected_of_reachConnected⟩

#print axioms separationConnected_iff_reachConnected

#print axioms buildPath_from_singleton_of_critical_completion

#print axioms separationConnected_of_vertexCritical6
#print axioms separationConnected_insert_of_crossing
#print axioms buildPath_connected_extension_of_critical_completion

end LowcliqueConnectedInsertion
