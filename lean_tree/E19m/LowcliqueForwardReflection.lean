import E19m.E2E
import E19m.TargetViability

/-!
# Lowclique forward-enumeration reflection skeleton

This module separates the proved, non-circular insertion-path closure argument from the
finite computational checker.  It intentionally does not assume that smart-generation
prunes are sound.  Those become independent necessity lemmas feeding `BuildPathFrom`.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E

namespace E19LowcliqueForwardReflection

/-- A forward insertion path from a root family `C` to a larger family.
Unlike order-free finite-set induction, this records that *some* insertion order
satisfies the prefix viability predicate at every step.  Connected spanning-tree
arguments, chromatic-horizon pruning and minimum-degree feasibility all feed this
single interface. -/
inductive BuildPathFrom (V : Fam → Prop) (C : Fam) : Fam → Prop where
  | root : V C → BuildPathFrom V C C
  | insert {W : Fam} {B : Finset (Fin 13)} :
      BuildPathFrom V C W → B ∉ W → V (insert B W) →
      BuildPathFrom V C (insert B W)

/-- Generic exact-isomorphism insertion closure.  This is the lowclique analogue of
terminal saturation, but the path is explicit so order-sensitive prunes such as
connectedness are not incorrectly asserted for arbitrary subfamilies. -/
theorem forward_reach_of_buildPath {ι : Type*} (states : ι → Fam)
    (V : Fam → Prop) (L : Fam → Finset (Fin 13) → Prop)
    (hstep : ∀ i (e : Fin 13 ≃ Fin 13) W B,
      states i = img e W → L W B → B ∉ W → V (insert B W) →
      ∃ i' e', states i' = img e' (insert B W))
    {C H : Fam} {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 C)
    (hpath : BuildPathFrom V C H)
    (hlegal : ∀ W B, BuildPathFrom V C W → B ∉ W → V (insert B W) → L W B) :
    ∃ i e, states i = img e H := by
  classical
  induction hpath with
  | root hv =>
      exact ⟨i0, e0, hroot⟩
  | insert hpath hnot hv ih =>
      obtain ⟨i, e, hi⟩ := ih
      obtain ⟨i', e', hi'⟩ := hstep i e _ _ hi
        (hlegal _ _ hpath hnot hv) hnot hv
      exact ⟨i', e', hi'⟩

/-- The operational step obligation a layer-closure certificate must establish. -/
def ForwardStepClosed (ι : Type*) (states : ι → Fam)
    (V : Fam → Prop) (L : Fam → Finset (Fin 13) → Prop) : Prop :=
  ∀ i (e : Fin 13 ≃ Fin 13) W B,
    states i = img e W → L W B → B ∉ W → V (insert B W) →
    ∃ i' e', states i' = img e' (insert B W)

theorem forward_reach_of_stepClosed {ι : Type*} (states : ι → Fam)
    {V : Fam → Prop} {L : Fam → Finset (Fin 13) → Prop}
    (hclosed : ForwardStepClosed ι states V L)
    {C H : Fam} {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 C)
    (hpath : BuildPathFrom V C H)
    (hlegal : ∀ W B, BuildPathFrom V C W → B ∉ W → V (insert B W) → L W B) :
    ∃ i e, states i = img e H :=
  forward_reach_of_buildPath states V L hclosed hroot hpath hlegal

/-! ### Semantic intersection-graph coloring -/

def ProperBlockColoring (F : Fam) (k : ℕ) (c : F → Fin k) : Prop :=
  ∀ A B : F, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

def ColorableK (F : Fam) (k : ℕ) : Prop :=
  ∃ c : F → Fin k, ProperBlockColoring F k c

theorem colorable_subset {W H : Fam} {k : ℕ} (hWH : W ⊆ H) :
    ColorableK H k → ColorableK W k := by
  rintro ⟨c, hc⟩
  refine ⟨fun A => c ⟨A.1, hWH A.2⟩, ?_⟩
  intro A B hne hinter
  have hneH : (⟨A.1, hWH A.2⟩ : H) ≠ ⟨B.1, hWH B.2⟩ := by
    intro h
    exact hne (Subtype.ext (congrArg (fun x : H => x.1) h))
  exact hc ⟨A.1, hWH A.2⟩ ⟨B.1, hWH B.2⟩ hneH hinter

theorem colorable_mono {F : Fam} {k K : ℕ} (hKK : k ≤ K) :
    ColorableK F k → ColorableK F K := by
  rintro ⟨c, hc⟩
  refine ⟨fun A => Fin.castLE hKK (c A), ?_⟩
  intro A B hne hinter heq
  exact hc A B hne hinter (Fin.castLE_injective hKK heq)

/-- Adding one intersection-graph vertex can raise the required number of colors by
at most one: give the new vertex the fresh zero color and shift all old colors. -/
theorem colorable_insert_add_one {W : Fam} {B : Finset (Fin 13)} {k : ℕ} :
    ColorableK W k → ColorableK (insert B W) (k + 1) := by
  classical
  intro hw
  by_cases hB : B ∈ W
  · rw [insert_eq_of_mem hB]
    exact colorable_mono (Nat.le_add_right k 1) hw
  obtain ⟨c, hc⟩ := hw
  have memW (X : ↥(insert B W)) (hX : X.1 ≠ B) : X.1 ∈ W := by
    have hm := X.2
    rw [mem_insert] at hm
    rcases hm with h | h
    · exact absurd h hX
    · exact h
  let c' : ↥(insert B W) → Fin (k + 1) := fun X =>
    if hX : X.1 = B then 0 else Fin.succ (c ⟨X.1, memW X hX⟩)
  refine ⟨c', ?_⟩
  intro X Y hne hinter
  by_cases hX : X.1 = B <;> by_cases hY : Y.1 = B
  · intro _
    exact hne (Subtype.ext (hX.trans hY.symm))
  · have hxv : c' X = 0 := by
      dsimp [c']
      rw [dif_pos hX]
    have hyv : c' Y = Fin.succ (c ⟨Y.1, memW Y hY⟩) := by
      dsimp [c']
      rw [dif_neg hY]
    intro he
    rw [hxv, hyv] at he
    exact (Fin.succ_ne_zero _) he.symm
  · have hxv : c' X = Fin.succ (c ⟨X.1, memW X hX⟩) := by
      dsimp [c']
      rw [dif_neg hX]
    have hyv : c' Y = 0 := by
      dsimp [c']
      rw [dif_pos hY]
    intro he
    rw [hxv, hyv] at he
    exact (Fin.succ_ne_zero _) he
  · have hneW : (⟨X.1, memW X hX⟩ : W) ≠ ⟨Y.1, memW Y hY⟩ := by
      intro h
      exact hne (Subtype.ext (congrArg (fun z : W => z.1) h))
    have base := hc ⟨X.1, memW X hX⟩ ⟨Y.1, memW Y hY⟩ hneW hinter
    have hxv : c' X = Fin.succ (c ⟨X.1, memW X hX⟩) := by
      dsimp [c']
      rw [dif_neg hX]
    have hyv : c' Y = Fin.succ (c ⟨Y.1, memW Y hY⟩) := by
      dsimp [c']
      rw [dif_neg hY]
    intro hsucc
    rw [hxv, hyv] at hsucc
    exact base (Fin.succ_injective _ hsucc)

theorem colorable_union_add_card {W D : Fam} {k : ℕ} :
    ColorableK W k → ColorableK (W ∪ D) (k + D.card) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
      intro h
      simpa using h
  | @insert B D hB ih =>
      intro h
      have hstep := colorable_insert_add_one (W := W ∪ D) (B := B) (k := k + D.card) (ih h)
      rw [Finset.union_insert, Finset.card_insert_of_notMem hB]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep

theorem colorable_union_add_le {W D : Fam} {k r : ℕ} (hdr : D.card ≤ r) :
    ColorableK W k → ColorableK (W ∪ D) (k + r) := by
  intro h
  exact colorable_mono (Nat.add_le_add_left hdr k) (colorable_union_add_card h)

/-- Direct semantic justification of chromatic-horizon pruning.  If at most `r`
blocks remain and the current prefix is `(5-r)`-colorable, every completion is
5-colorable, hence cannot be a non-5-colorable exact-critical core. -/
theorem colorable_completion_chromatic_horizon {W H : Fam} {r : ℕ}
    (hWH : W ⊆ H) (hremain : (H \ W).card ≤ r) (hr : r ≤ 5) :
    ColorableK W (5 - r) → ColorableK H 5 := by
  intro hw
  have hcol := colorable_union_add_le (W := W) (D := H \ W) hremain hw
  rw [Nat.sub_add_cancel hr] at hcol
  rwa [Finset.union_sdiff_of_subset hWH] at hcol

/-- Terminal support/cost horizon inherited from exact-target viability.  Unlike a
sharp terminal support equality, this is sound for low-support critical cores because
`H` may include extension blocks outside the core. -/
theorem support_horizon_of_completion {W H : Fam} (hWH : W ⊆ H)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5) (hcost : costF H ≤ 23) :
    (H.biUnion id).card ≤ (W.biUnion id).card + 3 * ((23 - costF W) / 2) :=
  E19TargetViability.completion_support_bound hWH hsz hcost

theorem exists_fin5_not_mem {s : Finset (Fin 5)} (hs : s.card ≤ 4) : ∃ z, z ∉ s := by
  have hlt : s.card < (Finset.univ : Finset (Fin 5)).card := by
    simp
    omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨z, hz⟩

noncomputable def neighborBlocks (F : Fam) (A : Finset (Fin 13)) : Fam :=
  (F.erase A).filter fun B => (A ∩ B).Nonempty

noncomputable def intersectionDegree (F : Fam) (A : Finset (Fin 13)) : ℕ :=
  (neighborBlocks F A).card

theorem colorable_of_delete_degree_le4 {F : Fam} {A : Finset (Fin 13)}
    (_hA : A ∈ F) (hdeg : intersectionDegree F A ≤ 4)
    (hdel : ColorableK (F.erase A) 5) : ColorableK F 5 := by
  classical
  obtain ⟨c, hc⟩ := hdel
  have memErase (X : F) (hX : X.1 ≠ A) : X.1 ∈ F.erase A :=
    Finset.mem_erase.mpr ⟨hX, X.2⟩
  have memEraseOfNeighbor {B : Finset (Fin 13)} (hB : B ∈ neighborBlocks F A) :
      B ∈ F.erase A := by
    exact (Finset.mem_filter.mp hB).1
  let colB (B : Finset (Fin 13)) : Fin 5 :=
    if hB : B ∈ neighborBlocks F A then c ⟨B, memEraseOfNeighbor hB⟩ else ⟨0, by norm_num⟩
  let used : Finset (Fin 5) := (neighborBlocks F A).image colB
  have husedcard : used.card ≤ 4 := by
    calc used.card ≤ (neighborBlocks F A).card := Finset.card_image_le
      _ ≤ 4 := hdeg
  obtain ⟨z, hz⟩ := exists_fin5_not_mem husedcard
  let c' : F → Fin 5 := fun X =>
    if hX : X.1 = A then z else c ⟨X.1, memErase X hX⟩
  refine ⟨c', ?_⟩
  intro X Y hne hinter
  by_cases hX : X.1 = A <;> by_cases hY : Y.1 = A
  · intro _
    exact hne (Subtype.ext (hX.trans hY.symm))
  · have hYerase : Y.1 ∈ F.erase A := memErase Y hY
    have hinter' : (A ∩ Y.1).Nonempty := by rwa [← hX]
    have hYn : Y.1 ∈ neighborBlocks F A := by
      simp [neighborBlocks, hYerase, hinter']
    have hxv : c' X = z := by
      dsimp [c']
      rw [dif_pos hX]
    have hyv : c' Y = c ⟨Y.1, hYerase⟩ := by
      dsimp [c']
      rw [dif_neg hY]
    have hcolY : colB Y.1 = c ⟨Y.1, hYerase⟩ := by
      simp [colB, hYn]
    have hin : colB Y.1 ∈ used := Finset.mem_image_of_mem _ hYn
    intro he
    rw [hxv, hyv, ← hcolY] at he
    exact hz (he ▸ hin)
  · have hXerase : X.1 ∈ F.erase A := memErase X hX
    have hinter' : (A ∩ X.1).Nonempty := by
      rw [← hY]
      simpa [Finset.inter_comm] using hinter
    have hXn : X.1 ∈ neighborBlocks F A := by
      simp [neighborBlocks, hXerase, hinter']
    have hyv : c' Y = z := by
      dsimp [c']
      rw [dif_pos hY]
    have hxv : c' X = c ⟨X.1, hXerase⟩ := by
      dsimp [c']
      rw [dif_neg hX]
    have hcolX : colB X.1 = c ⟨X.1, hXerase⟩ := by
      simp [colB, hXn]
    have hin : colB X.1 ∈ used := Finset.mem_image_of_mem _ hXn
    intro he
    rw [hxv, hyv, ← hcolX] at he
    exact hz (he.symm ▸ hin)
  · have hneE : (⟨X.1, memErase X hX⟩ : F.erase A) ≠ ⟨Y.1, memErase Y hY⟩ := by
      intro h
      exact hne (Subtype.ext (congrArg (fun z : F.erase A => z.1) h))
    have base := hc ⟨X.1, memErase X hX⟩ ⟨Y.1, memErase Y hY⟩ hneE hinter
    have hxv : c' X = c ⟨X.1, memErase X hX⟩ := by
      dsimp [c']
      rw [dif_neg hX]
    have hyv : c' Y = c ⟨Y.1, memErase Y hY⟩ := by
      dsimp [c']
      rw [dif_neg hY]
    intro he
    rw [hxv, hyv] at he
    exact base he

theorem neighborBlocks_mono {W H : Fam} (hWH : W ⊆ H) {A : Finset (Fin 13)} :
    neighborBlocks W A ⊆ neighborBlocks H A := by
  intro B hB
  rcases Finset.mem_filter.mp hB with ⟨hBe, hint⟩
  rcases Finset.mem_erase.mp hBe with ⟨hne, hBW⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hWH hBW⟩, hint⟩

theorem intersectionDegree_mono {W H : Fam} (hWH : W ⊆ H) {A : Finset (Fin 13)} :
    intersectionDegree W A ≤ intersectionDegree H A :=
  Finset.card_le_card (neighborBlocks_mono hWH)

theorem intersectionDegree_le_add_diff {W H : Fam} (hWH : W ⊆ H) {A : Finset (Fin 13)} :
    intersectionDegree H A ≤ intersectionDegree W A + (H \ W).card := by
  classical
  let D := H \ W
  have hsub : neighborBlocks H A ⊆ neighborBlocks W A ∪ D := by
    intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBe, hint⟩
    rcases Finset.mem_erase.mp hBe with ⟨hne, hBH⟩
    by_cases hBW : B ∈ W
    · exact Finset.mem_union_left D (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hBW⟩, hint⟩)
    · exact Finset.mem_union_right (neighborBlocks W A) (Finset.mem_sdiff.mpr ⟨hBH, hBW⟩)
  calc
    intersectionDegree H A ≤ (neighborBlocks W A ∪ D).card := Finset.card_le_card hsub
    _ ≤ (neighborBlocks W A).card + D.card := Finset.card_union_le _ _
    _ = intersectionDegree W A + (H \ W).card := rfl

def remainingCapacity (W : Fam) : ℕ :=
  min (11 - W.card) ((23 - costF W) / 2)

theorem two_le_costof_card {U : Finset (Fin 13)} (h3 : 3 ≤ U.card) (h5 : U.card ≤ 5) :
    2 ≤ costof U.card := by
  interval_cases U.card <;> simp [costof]

theorem two_mul_card_le_costF (F : Fam)
    (hsz : ∀ U ∈ F, 3 ≤ U.card ∧ U.card ≤ 5) :
    2 * F.card ≤ costF F := by
  unfold costF
  calc
    2 * F.card = ∑ U ∈ F, 2 := by
      rw [Finset.sum_const]
      simp [Nat.nsmul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ U ∈ F, costof U.card :=
      Finset.sum_le_sum fun U hU => two_le_costof_card (hsz U hU).1 (hsz U hU).2

/-- The number of blocks still absent from a prefix is bounded by both the depth
horizon and the remaining cost budget. -/
theorem remaining_diff_le_capacity {W H : Fam} (hWH : W ⊆ H)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hcost : costF H ≤ 23) (hdepth : H.card ≤ 11) :
    (H \ W).card ≤ remainingCapacity W := by
  classical
  let D := H \ W
  have hunion : W ∪ D = H := Finset.union_sdiff_of_subset hWH
  have hdisj : Disjoint W D := Finset.disjoint_sdiff
  have hcardH : H.card = W.card + D.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hdepthD : D.card ≤ 11 - W.card := by omega
  have hcostsplit : costF H = costF W + costF D := by
    unfold costF
    rw [← hunion, Finset.sum_union hdisj]
  have hszD : ∀ U ∈ D, 3 ≤ U.card ∧ U.card ≤ 5 := by
    intro U hU
    exact hsz U ((Finset.mem_sdiff.mp hU).1)
  have htwice : 2 * D.card ≤ costF D := two_mul_card_le_costF D hszD
  have hbudget2 : 2 * D.card ≤ 23 - costF W := by omega
  have hcostD : D.card ≤ (23 - costF W) / 2 := by
    rw [Nat.le_div_iff_mul_le Nat.zero_lt_two]
    simpa [Nat.mul_comm] using hbudget2
  exact le_min hdepthD hcostD

def degreePotentialOK (W : Fam) : Prop :=
  ∀ A ∈ W, 5 ≤ intersectionDegree W A + remainingCapacity W

/-- Positive-color/terminal alternative underlying chromatic-horizon pruning:
a state is either already non-5-colorable (a terminal candidate) or, if it is a
5-colorable prefix, it must not be colorable within the horizon that would make
every completion 5-colorable. -/
def chromaticHorizonOK (W : Fam) : Prop :=
  ¬ ColorableK W 5 ∨
    5 ≤ remainingCapacity W ∨ ¬ ColorableK W (5 - remainingCapacity W)

/-- Vertex-critical exact-six intersection-graph core. -/
def VertexCritical6 (F : Fam) : Prop :=
  ¬ ColorableK F 5 ∧ ∀ A ∈ F, ColorableK (F.erase A) 5

theorem critical_mindegree_five {F : Fam} {A : Finset (Fin 13)}
    (hA : A ∈ F) (hcrit : VertexCritical6 F) : 5 ≤ intersectionDegree F A := by
  by_contra hlt
  have hle : intersectionDegree F A ≤ 4 := by omega
  exact hcrit.1 (colorable_of_delete_degree_le4 hA hle (hcrit.2 A hA))



theorem chromaticHorizonOK_of_noncolorable_completion {W H : Fam}
    (hWH : W ⊆ H)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hcost : costF H ≤ 23) (hdepth : H.card ≤ 11)
    (hH : ¬ ColorableK H 5) : chromaticHorizonOK W := by
  classical
  by_cases hW5 : ColorableK W 5
  · right
    by_cases hr5 : 5 ≤ remainingCapacity W
    · exact Or.inl hr5
    · right
      intro hlow
      have hrem := remaining_diff_le_capacity hWH hsz hcost hdepth
      have hrlt : remainingCapacity W < 5 := Nat.lt_of_not_ge hr5
      have hrle : remainingCapacity W ≤ 5 := Nat.le_of_lt hrlt
      exact hH (colorable_completion_chromatic_horizon hWH hrem hrle hlow)
  · exact Or.inl hW5

theorem degreePotentialOK_of_critical_completion {W H : Fam}
    (hWH : W ⊆ H)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hcost : costF H ≤ 23) (hdepth : H.card ≤ 11)
    (hcrit : VertexCritical6 H) : degreePotentialOK W := by
  intro A hA
  have hAH : A ∈ H := hWH hA
  have hmin := critical_mindegree_five hAH hcrit
  have hgrow := intersectionDegree_le_add_diff hWH (A := A)
  have hcap := remaining_diff_le_capacity hWH hsz hcost hdepth
  omega

def smartViableSemantic (W : Fam) : Prop :=
  W.card ≤ 11 ∧ costF W ≤ 23 ∧ degreePotentialOK W ∧ chromaticHorizonOK W

theorem smartViableSemantic_of_critical_completion {W H : Fam}
    (hWH : W ⊆ H)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hcost : costF H ≤ 23) (hdepth : H.card ≤ 11)
    (hcrit : VertexCritical6 H) : smartViableSemantic W := by
  have hWcard : W.card ≤ 11 := (Finset.card_le_card hWH).trans hdepth
  have hWcost : costF W ≤ 23 := by
    have hle : costF W ≤ costF H := Finset.sum_le_sum_of_subset hWH
    omega
  exact ⟨hWcard, hWcost,
    degreePotentialOK_of_critical_completion hWH hsz hcost hdepth hcrit,
    chromaticHorizonOK_of_noncolorable_completion hWH hsz hcost hdepth hcrit.1⟩

/-! ### Executable-format specification layer -/

/-- Decode a row of sorted 13-bit masks as a block family. -/
def stateOfMasks (ms : List ℕ) : Fam :=
  (ms.map (decode 13)).toFinset

theorem mem_stateOfMasks {ms : List ℕ} {A : Finset (Fin 13)} :
    A ∈ stateOfMasks ms ↔ ∃ u ∈ ms, decode 13 u = A := by
  simp [stateOfMasks]


theorem stateOfMasks_perm {xs ys : List ℕ} (h : List.Perm xs ys) :
    stateOfMasks xs = stateOfMasks ys := by
  ext A
  simp [stateOfMasks, h.mem_iff]

theorem stateOfMasks_eq_image (ms : List ℕ) :
    stateOfMasks ms = ms.toFinset.image (decode 13) := by
  ext A
  simp [stateOfMasks]

/-- Positive row-isomorphism witness: applying permutation `w` to the parent row plus
`added`, then sorting the unordered row, yields the child row exactly. -/
def isoRowOK (w added : ℕ) (parent child : List ℕ) : Bool :=
  permOK 13 w &&
  decide (child = ((added :: parent).map (applyMaskPos 13 w)).insertionSort (· ≤ ·))

theorem isoRowOK_sound {w added : ℕ} {parent child : List ℕ}
    (h : isoRowOK w added parent child = true) :
    ∃ e : Fin 13 ≃ Fin 13,
      stateOfMasks child = img e (insert (decode 13 added) (stateOfMasks parent)) := by
  classical
  simp only [isoRowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp, hchild⟩ := h
  let e : Fin 13 ≃ Fin 13 := posEquiv (by norm_num) hp
  refine ⟨e, ?_⟩
  have hperm : List.Perm (((added :: parent).map (applyMaskPos 13 w)).insertionSort (· ≤ ·))
      ((added :: parent).map (applyMaskPos 13 w)) :=
    List.perm_insertionSort _ _
  have hsame : stateOfMasks child =
      stateOfMasks ((added :: parent).map (applyMaskPos 13 w)) := by
    rw [hchild]
    exact stateOfMasks_perm hperm
  rw [stateOfMasks_eq_image, stateOfMasks_eq_image] at hsame
  have hrelabel := image_relabel (n := 13) (by norm_num) hp (added :: parent)
  have hcons : (added :: parent).toFinset.image (decode 13) =
      insert (decode 13 added) (stateOfMasks parent) := by
    rw [stateOfMasks_eq_image]
    simp
  rw [stateOfMasks_eq_image child]
  calc
    (child.toFinset.image (decode 13)) =
        ((added :: parent).map (applyMaskPos 13 w)).toFinset.image (decode 13) := hsame
    _ = ((added :: parent).toFinset.image (decode 13)).image
        (Finset.map e.toEmbedding) := hrelabel
    _ = img e (insert (decode 13 added) (stateOfMasks parent)) := by
      rw [hcons]

/-- Positive large-block intersection-coloring witness, with `blocks` given as a flat
mask row and `groups` as color classes of those masks. -/
def largeRowColorOK (k : ℕ) (blocks : List ℕ) (groups : List (List ℕ)) : Bool :=
  blocks.all (· < 2^13) &&
  decide (groups.length ≤ k) &&
  groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
  blocks.all (fun a => groups.any fun g => g.contains a)

theorem largeRowColorOK_sound {k : ℕ} {blocks : List ℕ} {groups : List (List ℕ)}
    (h : largeRowColorOK k blocks groups = true) :
    ColorableK (stateOfMasks blocks) k := by
  classical
  simp only [largeRowColorOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨bound, size⟩, clean⟩, hbl⟩ := h
  have bound13 : ∀ u ∈ blocks, u < 2^13 := by
    intro u hu
    exact bound u hu
  have covered (A : stateOfMasks blocks) : ∃ g ∈ groups, encode A.1 ∈ g := by
    obtain ⟨u, hu, huA⟩ := mem_stateOfMasks.mp A.2
    have inGroup : (groups.any fun g => g.contains (encode A.1)) = true := by
      rw [← huA, encode_decode (bound13 u hu)]
      exact hbl u hu
    obtain ⟨g, hg, hmem⟩ := List.any_eq_true.mp inGroup
    exact ⟨g, hg, List.contains_iff_mem.mp hmem⟩
  let c : stateOfMasks blocks → Fin k := fun A =>
    ⟨groups.idxOf (Classical.choose (covered A)),
      lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr (Classical.choose_spec (covered A)).1) size⟩
  refine ⟨c, ?_⟩
  intro A B hne hinter
  intro heq
  have idx : groups.idxOf (Classical.choose (covered A)) =
      groups.idxOf (Classical.choose (covered B)) :=
    congrArg Fin.val heq
  have specA := Classical.choose_spec (covered A)
  have specB := Classical.choose_spec (covered B)
  have same : Classical.choose (covered A) = Classical.choose (covered B) := by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr specA.1),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr specB.1)]
    simp only [idx]
  have pair := clean _ specA.1 _ specA.2 _ (same ▸ specB.2)
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at pair
  rcases pair with henc | hdisj
  · exact hne (Subtype.ext (encode_injective henc))
  · have hzero : (encode A.1 &&& encode B.1) ≠ 0 :=
      (inter_nonzero_iff A.1 B.1).mpr hinter
    exact hzero hdisj

/-- A positive coloring-witness checker.  Only the sound direction is required for
completeness certificates: colorings used to keep a prefix alive, or to justify a
chromatic-horizon prune, are positive witnesses.  A `false` result is not a semantic
non-colorability proof and is never needed for catalog soundness. -/
structure PositiveColoringChecker where
  check : List ℕ → ℕ → Bool
  sound : ∀ ms k, check ms k = true → ColorableK (stateOfMasks ms) k

/-- Cost/depth remaining-block bound used by the smart generator. -/
def remainingBlocksMax (depth cost : ℕ) : ℕ :=
  min (11 - depth) ((23 - cost) / 2)

/-- Chromatic-horizon color bound.  If at most `r` blocks remain and a prefix is
`(5-r)`-colorable, the final intersection graph is 5-colorable. -/
def chromaticHorizonK (r : ℕ) : ℕ := 5 - r

/-- Executable-shape parent viability predicate.  `degreeOK` and `connectedOK` are
parameters here because the point of this module is to expose, not hide, the exact
finite computations that a certificate must reflect. -/
def smartParentViable (χ : PositiveColoringChecker)
    (connectedOK degreeOK : List ℕ → Bool) (ms : List ℕ) (depth cost : ℕ) : Bool :=
  connectedOK ms &&
  degreeOK ms &&
  χ.check ms 5 &&
  decide (0 < remainingBlocksMax depth cost) &&
  (let r := remainingBlocksMax depth cost
   let hk := chromaticHorizonK r
   !χ.check ms hk)

/-- Generator-shape raw terminal leaf test.  The negative color bit is operational
only; it is not a semantic non-colorability proof.  This is sufficient because the
completeness path uses the mathematical fact that strict prefixes of a critical core
are 5-colorable, while an over-inclusive terminal catalog is harmless. -/
def smartTerminalCandidate (χ : PositiveColoringChecker)
    (connectedOK : List ℕ → Bool) (ms : List ℕ) : Bool :=
  connectedOK ms && !χ.check ms 5

#print axioms forward_reach_of_buildPath
#print axioms colorable_subset
#print axioms colorable_union_add_le
#print axioms colorable_completion_chromatic_horizon
#print axioms support_horizon_of_completion
#print axioms critical_mindegree_five
#print axioms remaining_diff_le_capacity
#print axioms chromaticHorizonOK_of_noncolorable_completion
#print axioms degreePotentialOK_of_critical_completion
#print axioms smartViableSemantic_of_critical_completion
#print axioms largeRowColorOK_sound
#print axioms isoRowOK_sound

end E19LowcliqueForwardReflection
