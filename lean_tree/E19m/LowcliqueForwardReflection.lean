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

/-! ### Exact-H4 pair double-counting arithmetic -/

def allPairs : Finset (Finset (Fin 13)) := (Finset.univ : Finset (Fin 13)).powersetCard 2
def blockPairs (a : Finset (Fin 13)) : Finset (Finset (Fin 13)) := a.powersetCard 2

theorem allPairs_card : allPairs.card = 78 := by decide +kernel

theorem blockPairs_pairwiseDisjoint (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    (↑L : Set (Finset (Fin 13))).PairwiseDisjoint blockPairs := by
  classical
  rw [Finset.pairwiseDisjoint_iff]
  intro a ha b hb hinter
  by_contra hne
  obtain ⟨p, hp⟩ := hinter
  have hpa : p ∈ blockPairs a := (Finset.mem_inter.mp hp).1
  have hpb : p ∈ blockPairs b := (Finset.mem_inter.mp hp).2
  rcases Finset.mem_powersetCard.mp hpa with ⟨hpaSub, hpcard⟩
  rcases Finset.mem_powersetCard.mp hpb with ⟨hpbSub, -⟩
  have hpinter : p ⊆ a ∩ b := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨hpaSub hx, hpbSub hx⟩
  have h2 : 2 ≤ (a ∩ b).card := hpcard ▸ Finset.card_le_card hpinter
  have h1 := hlin a ha b hb hne
  omega

theorem pairCover_biUnion (L : Finset (Finset (Fin 13)))
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    L.biUnion blockPairs = allPairs := by
  classical
  ext p
  constructor
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨a, ha, hpa⟩
    rcases Finset.mem_powersetCard.mp hpa with ⟨-, hpcard⟩
    exact Finset.mem_powersetCard.mpr ⟨by intro x hx; exact Finset.mem_univ x, hpcard⟩
  · intro hp
    rcases Finset.mem_powersetCard.mp hp with ⟨-, hpcard⟩
    rcases Finset.card_eq_two.mp hpcard with ⟨i, j, hij, rfl⟩
    obtain ⟨e, he, hi, hj⟩ := hcov i j hij
    apply Finset.mem_biUnion.mpr
    refine ⟨e, he, ?_⟩
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact hi
      · exact hj
    · simp [hij]


theorem sum_choose_two_eq_78 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ L, a.card.choose 2 = 78 := by
  classical
  have hdisj := blockPairs_pairwiseDisjoint L hlin
  calc
    ∑ a ∈ L, a.card.choose 2
        = ∑ a ∈ L, (blockPairs a).card := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [blockPairs, Finset.card_powersetCard]
    _ = (L.biUnion blockPairs).card := (Finset.card_biUnion hdisj).symm
    _ = allPairs.card := by rw [pairCover_biUnion L hcov]
    _ = 78 := allPairs_card


def largeBlocksL (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L.filter fun a => 3 ≤ a.card

theorem choose2_eq_costof_add_one {n : ℕ} (h3 : 3 ≤ n) (h5 : n ≤ 5) :
    n.choose 2 = costof n + 1 := by
  interval_cases n <;> rfl

theorem exactH4_largeCost_eq (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hmax5 : ∀ a ∈ L, a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    costF (largeBlocksL L) = 78 - L.card := by
  classical
  have hsum := sum_choose_two_eq_78 L hlin hcov
  have hsplit := Finset.sum_filter_add_sum_filter_not L (fun a => 3 ≤ a.card) (fun a => a.card.choose 2)
  have hnotlarge_sum :
      ∑ a ∈ L.filter (fun a => ¬ 3 ≤ a.card), a.card.choose 2 =
        (L.filter (fun a => ¬ 3 ≤ a.card)).card := by
    calc
      ∑ a ∈ L.filter (fun a => ¬ 3 ≤ a.card), a.card.choose 2
          = ∑ a ∈ L.filter (fun a => ¬ 3 ≤ a.card), 1 := by
            apply Finset.sum_congr rfl
            intro a ha
            have haL : a ∈ L := (Finset.mem_filter.mp ha).1
            have hlt : ¬ 3 ≤ a.card := (Finset.mem_filter.mp ha).2
            have h2 : a.card = 2 := by
              have hs := hsize a haL
              omega
            rw [h2]
            rfl
      _ = (L.filter (fun a => ¬ 3 ≤ a.card)).card := by simp
  have hcard := Finset.card_filter_add_card_filter_not (s := L) (fun a => 3 ≤ a.card)
  have hlargesum :
      ∑ a ∈ L.filter (fun a => 3 ≤ a.card), a.card.choose 2 =
        costF (largeBlocksL L) + (largeBlocksL L).card := by
    unfold costF largeBlocksL
    calc
      ∑ a ∈ L.filter (fun a => 3 ≤ a.card), a.card.choose 2
          = ∑ a ∈ L.filter (fun a => 3 ≤ a.card), (costof a.card + 1) := by
            apply Finset.sum_congr rfl
            intro a ha
            have ha3 : 3 ≤ a.card := (Finset.mem_filter.mp ha).2
            have haL : a ∈ L := (Finset.mem_filter.mp ha).1
            exact choose2_eq_costof_add_one ha3 (hmax5 a haL)
      _ = (∑ a ∈ L.filter (fun a => 3 ≤ a.card), costof a.card) + (L.filter (fun a => 3 ≤ a.card)).card := by
            rw [Finset.sum_add_distrib]
            simp
  rw [← hsplit, hnotlarge_sum, hlargesum] at hsum
  have hcard2 : (largeBlocksL L).card + (L.filter fun a => ¬ 3 ≤ a.card).card = L.card := by
    simpa [largeBlocksL] using hcard
  omega

theorem exactH4_largeCost_le23 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hmax5 : ∀ a ∈ L, a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hcard55 : 55 ≤ L.card) :
    costF (largeBlocksL L) ≤ 23 := by
  rw [exactH4_largeCost_eq L hsize hmax5 hlin hcov]
  omega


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

def PairwiseIntersecting (S : Fam) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Nonempty

def NoPairwiseSix (F : Fam) : Prop :=
  ¬ ∃ S : Fam, S ⊆ F ∧ S.card = 6 ∧ PairwiseIntersecting S

def ReplicationCap5 (F : Fam) : Prop :=
  ∀ v : Fin 13, (F.filter fun B => v ∈ B).card ≤ 5

/-- Six blocks through one primal point form a pairwise-intersecting shadow six-clique.
Thus the highclique-free branch exactly justifies the generator's replication cap. -/
theorem replicationCap5_of_noPairwiseSix {F : Fam} (h6 : NoPairwiseSix F) :
    ReplicationCap5 F := by
  classical
  intro v
  by_contra hle
  have hge : 6 ≤ (F.filter fun B => v ∈ B).card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
  apply h6
  refine ⟨S, ?_, hScard, ?_⟩
  · intro B hB
    exact Finset.mem_filter.mp (hSsub hB) |>.1
  · intro A hA B hB hne
    have hvA : v ∈ A := Finset.mem_filter.mp (hSsub hA) |>.2
    have hvB : v ∈ B := Finset.mem_filter.mp (hSsub hB) |>.2
    exact ⟨v, Finset.mem_inter.mpr ⟨hvA, hvB⟩⟩

theorem noPairwiseSix_mono {W F : Fam} (hWF : W ⊆ F) (h6 : NoPairwiseSix F) :
    NoPairwiseSix W := by
  rintro ⟨S, hS, hcard, hpw⟩
  exact h6 ⟨S, hS.trans hWF, hcard, hpw⟩

/-- Geometric/cost legality of every actual completion step: lineation and
arithmetic constraints needed by the smart generator are necessarily satisfied
when the inserted block comes from the same feasible final family. -/
theorem legal_step_of_completion {W H : Fam} {B : Finset (Fin 13)}
    (hWH : W ⊆ H) (hB : B ∈ H) (hBW : B ∉ W)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hlin : ∀ U ∈ H, ∀ V ∈ H, U ≠ V → (U ∩ V).card ≤ 1)
    (hcost : costF H ≤ 23) : Legal W B := by
  refine ⟨(hsz B hB).1, (hsz B hB).2, ?_, ?_⟩
  · intro U hU
    have hUH : U ∈ H := hWH hU
    have hne : B ≠ U := by
      intro hEq
      exact hBW (hEq.symm ▸ hU)
    exact hlin B hB U hUH hne
  · have hle : costF (insert B W) ≤ costF H := by
      apply Finset.sum_le_sum_of_subset
      intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hUW
      · exact hB
      · exact hWH hUW
    have hsplit : costF (insert B W) = costF W + costof B.card := by
      unfold costF
      rw [Finset.sum_insert hBW]
      omega
    omega

theorem costF_eq_add_sdiff {C H : Fam} (hCH : C ⊆ H) :
    costF H = costF C + costF (H \ C) := by
  classical
  unfold costF
  rw [← Finset.sum_union Finset.disjoint_sdiff]
  congr 1
  exact (Finset.union_sdiff_of_subset hCH).symm

theorem costof_eq_two_iff_card_three {n : ℕ} (h3 : 3 ≤ n) (h5 : n ≤ 5) :
    costof n = 2 ↔ n = 3 := by
  interval_cases n <;> simp [costof]

/-- Once every catalog critical core has cost at least20, the terminal cost cap
leaves room for at most one extension block, and that block is necessarily a triple.
This is the arithmetic heart of the separate one-triple extension enumeration. -/
theorem extension_at_most_one_triple {C H : Fam}
    (hCH : C ⊆ H) (hCcost : 20 ≤ costF C) (hHcost : costF H ≤ 23)
    (hszH : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5) :
    (H \ C).card ≤ 1 ∧
      (∀ T ∈ H \ C, T.card = 3) := by
  classical
  let D := H \ C
  have hsplit := costF_eq_add_sdiff hCH
  have hsplitD : costF H = costF C + costF D := by simpa [D] using hsplit
  have hszD : ∀ U ∈ D, 3 ≤ U.card ∧ U.card ≤ 5 := by
    intro U hU
    exact hszH U (Finset.mem_sdiff.mp hU).1
  have htwo := two_mul_card_le_costF D hszD
  have hcardle : D.card ≤ 1 := by
    by_contra hnot
    have hge2 : 2 ≤ D.card := by omega
    omega
  refine ⟨hcardle, ?_⟩
  intro T hT
  have hTH : T ∈ H := (Finset.mem_sdiff.mp hT).1
  have hcostTle : costof T.card ≤ 3 := by
    have hlecost : costof T.card ≤ costF D := by
      unfold costF
      exact Finset.single_le_sum (fun U _ => Nat.zero_le (costof U.card)) hT
    omega
  have h3 := (hszH T hTH).1
  have h5 := (hszH T hTH).2
  interval_cases T.card <;> simp [costof] at hcostTle ⊢

/-! ### Critical-core intersection-graph connectedness -/

@[simps] def intersectionGraph (F : Fam) : SimpleGraph F where
  Adj A B := A ≠ B ∧ (A.1 ∩ B.1).Nonempty
  symm := ⟨fun A B h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨x,hx⟩
    exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mp hx|>.2, Finset.mem_inter.mp hx|>.1⟩⟩⟩
  loopless := ⟨fun A h => h.1 rfl⟩

theorem colorableK_iff_graph_colorable (F : Fam) (k : ℕ) :
    ColorableK F k ↔ (intersectionGraph F).Colorable k := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro A B hadj hEq
    rw [intersectionGraph_adj] at hadj
    exact hc A B hadj.1 hadj.2 hEq
  · rintro ⟨C⟩
    refine ⟨fun A => C A, ?_⟩
    intro A B hne hinter hEq
    have hadj : (intersectionGraph F).Adj A B := by
      rw [intersectionGraph_adj]
      exact ⟨hne,hinter⟩
    exact C.valid hadj hEq

theorem graph_nonempty_of_not_colorable {F : Fam} (h : ¬ ColorableK F 5) :
    Nonempty F := by
  by_contra hn
  apply h
  refine ⟨fun A => (hn ⟨A⟩).elim, ?_⟩
  intro A
  exact (hn ⟨A⟩).elim

theorem preconnected_of_forall_mem_component {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) (hall : ∀ v : V, v ∈ c.supp) : G.Preconnected := by
  intro u v
  have hu : G.connectedComponentMk u = c := hall u
  have hv : G.connectedComponentMk v = c := hall v
  exact SimpleGraph.ConnectedComponent.eq.mp (hu.trans hv.symm)

theorem intersectionGraph_preconnected_of_vertexCritical {F : Fam}
    (hcrit : VertexCritical6 F) : (intersectionGraph F).Preconnected := by
  classical
  by_contra hnot
  apply hcrit.1
  rw [colorableK_iff_graph_colorable]
  rw [SimpleGraph.colorable_iff_forall_connectedComponent]
  intro c
  have hout : ∃ z : F, z ∉ c.supp := by
    by_contra hz
    have hall : ∀ z : F, z ∈ c.supp := by
      intro z
      by_contra hzin
      exact hz ⟨z, hzin⟩
    exact hnot (preconnected_of_forall_mem_component (intersectionGraph F) c hall)
  obtain ⟨z, hzout⟩ := hout
  have hdel := hcrit.2 z.1 z.2
  rw [colorableK_iff_graph_colorable] at hdel
  rcases hdel with ⟨cz, hzprop⟩
  refine ⟨SimpleGraph.Coloring.mk (fun u : c =>
    cz ⟨u.1.1, Finset.mem_erase.mpr ⟨?_, u.1.2⟩⟩) ?_⟩
  · intro hEq
    apply hzout
    have huv : u.1 = z := Subtype.ext hEq
    exact huv ▸ u.2
  · intro u v hadj hEq
    have hadjG : (intersectionGraph F).Adj u.1 v.1 := by
      exact (c.toSimpleGraph_adj u.2 v.2).mp hadj
    rw [intersectionGraph_adj] at hadjG
    have huval : u.1.1 ∈ F.erase z.1 := Finset.mem_erase.mpr ⟨by
      intro hEq2
      apply hzout
      have huz : u.1 = z := Subtype.ext hEq2
      exact huz ▸ u.2, u.1.2⟩
    have hvval : v.1.1 ∈ F.erase z.1 := Finset.mem_erase.mpr ⟨by
      intro hEq2
      apply hzout
      have hvz : v.1 = z := Subtype.ext hEq2
      exact hvz ▸ v.2, v.1.2⟩
    have hneblocks : u.1.1 ≠ v.1.1 := by
      intro hEq2
      exact hadjG.1 (Subtype.ext hEq2)
    have hadjDel : (intersectionGraph (F.erase z.1)).Adj ⟨u.1.1, huval⟩ ⟨v.1.1, hvval⟩ := by
      rw [intersectionGraph_adj]
      have hneErase : (⟨u.1.1, huval⟩ : F.erase z.1) ≠ (⟨v.1.1, hvval⟩ : F.erase z.1) := by
        intro hsub
        exact hneblocks (congrArg (fun x : F.erase z.1 => x.1) hsub)
      exact ⟨hneErase, hadjG.2⟩
    exact hzprop hadjDel hEq

theorem intersectionGraph_connected_of_vertexCritical {F : Fam}
    (hcrit : VertexCritical6 F) : (intersectionGraph F).Connected :=
  { preconnected := intersectionGraph_preconnected_of_vertexCritical hcrit,
    nonempty := graph_nonempty_of_not_colorable hcrit.1 }


/-! ### Pure-finset connectedness and insertion-order extraction -/

def NoSplitConnected (F : Fam) : Prop :=
  ∀ U : Fam, U ⊆ F → U.Nonempty → U ≠ F →
    ∃ A ∈ U, ∃ B ∈ F \ U, (A ∩ B).Nonempty

theorem noSplitConnected_of_vertexCritical {F : Fam} (hcrit : VertexCritical6 F) :
    NoSplitConnected F := by
  classical
  intro U hUF hUnon hUne
  by_contra hsplit
  push_neg at hsplit
  rcases hUnon with ⟨x, hxU⟩
  have hxF : x ∈ F := hUF hxU
  have hproper : ∃ y ∈ F \ U, True := by
    by_contra hnone
    push_neg at hnone
    have hFU : F ⊆ U := by
      intro z hzF
      by_contra hzU
      exact hnone z (Finset.mem_sdiff.mpr ⟨hzF, hzU⟩)
    exact hUne (Finset.Subset.antisymm hUF hFU)
  rcases hproper with ⟨y, hyD, -⟩
  have hyF : y ∈ F := (Finset.mem_sdiff.mp hyD).1
  have hyU : y ∉ U := (Finset.mem_sdiff.mp hyD).2
  have hxD : x ∉ F \ U := by
    intro hx
    exact (Finset.mem_sdiff.mp hx).2 hxU
  -- colorings after deleting a vertex from the opposite side
  have hdelU := hcrit.2 y hyF
  have hdelD := hcrit.2 x hxF
  rcases hdelU with ⟨cU, hcU⟩
  rcases hdelD with ⟨cD, hcD⟩
  have hUsub : U ⊆ F.erase y := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨by
      intro hay
      exact hyU (hay ▸ ha), hUF ha⟩
  have hDsub : F \ U ⊆ F.erase x := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨by
      intro hax
      exact hxD (hax ▸ ha), (Finset.mem_sdiff.mp ha).1⟩
  apply hcrit.1
  refine ⟨fun A => if hA : A.1 ∈ U then cU ⟨A.1, hUsub hA⟩ else cD ⟨A.1, ?_⟩, ?_⟩
  · have hAF : A.1 ∈ F := A.2
    have hnotU : A.1 ∉ U := hA
    exact hDsub (Finset.mem_sdiff.mpr ⟨hAF, hnotU⟩)
  · intro A B hne hinter hEq
    by_cases hAU : A.1 ∈ U <;> by_cases hBU : B.1 ∈ U
    · have hA' := hAU
      have hB' := hBU
      simp [hA', hB'] at hEq
      have hne' : (⟨A.1, hUsub hA'⟩ : F.erase y) ≠ ⟨B.1, hUsub hB'⟩ := by
        intro hsub
        exact hne (Subtype.ext (congrArg (fun z : F.erase y => z.1) hsub))
      exact hcU ⟨A.1, hUsub hA'⟩ ⟨B.1, hUsub hB'⟩ hne' hinter hEq
    · have hcross : (A.1 ∩ B.1).Nonempty := hinter
      have hBdiff : B.1 ∈ F \ U := Finset.mem_sdiff.mpr ⟨B.2, hBU⟩
      exact (Finset.nonempty_iff_ne_empty.mp hcross) (hsplit A.1 hAU B.1 hBdiff)
    · have hcross : (A.1 ∩ B.1).Nonempty := hinter
      have hAdiff : A.1 ∈ F \ U := Finset.mem_sdiff.mpr ⟨A.2, hAU⟩
      -- crossing in the opposite orientation follows by symmetry of intersection
      have hinter' : (B.1 ∩ A.1).Nonempty := by
        rcases hcross with ⟨z,hz⟩
        exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_inter.mp hz|>.2, Finset.mem_inter.mp hz|>.1⟩⟩
      exact (Finset.nonempty_iff_ne_empty.mp hinter') (hsplit B.1 hBU A.1 hAdiff)
    · have hA' : A.1 ∉ U := hAU
      have hB' : B.1 ∉ U := hBU
      simp [hA', hB'] at hEq
      have hAdiff : A.1 ∈ F \ U := Finset.mem_sdiff.mpr ⟨A.2, hA'⟩
      have hBdiff : B.1 ∈ F \ U := Finset.mem_sdiff.mpr ⟨B.2, hB'⟩
      have hne' : (⟨A.1, hDsub hAdiff⟩ : F.erase x) ≠ ⟨B.1, hDsub hBdiff⟩ := by
        intro hsub
        exact hne (Subtype.ext (congrArg (fun z : F.erase x => z.1) hsub))
      exact hcD ⟨A.1, hDsub hAdiff⟩ ⟨B.1, hDsub hBdiff⟩ hne' hinter hEq


inductive ViableConnectedGrowth (V : Fam → Prop) : Fam → Prop
  | singleton (B : Finset (Fin 13)) : V {B} → ViableConnectedGrowth V {B}
  | insert {W : Fam} {B : Finset (Fin 13)} :
      ViableConnectedGrowth V W → B ∉ W →
      (∃ A ∈ W, (A ∩ B).Nonempty) → V (insert B W) →
      ViableConnectedGrowth V (insert B W)

theorem ViableConnectedGrowth.nonempty {V : Fam → Prop} {W : Fam}
    (hg : ViableConnectedGrowth V W) : W.Nonempty := by
  induction hg with
  | singleton B hv => simp
  | insert hg hnot hlink hv ih =>
      rename_i W B
      exact ⟨B, Finset.mem_insert_self B W⟩

theorem extend_viable_connected_growth_aux (F : Fam) (hns : NoSplitConnected F)
    (V : Fam → Prop) (hvall : ∀ W : Fam, W ⊆ F → V W) :
    ∀ n : ℕ, ∀ W : Fam, W ⊆ F → ViableConnectedGrowth V W →
      (F \ W).card ≤ n → ViableConnectedGrowth V F := by
  classical
  intro n
  induction n with
  | zero =>
      intro W hWF hg hdiff
      have hz : (F \ W).card = 0 := by omega
      have hempty : F \ W = ∅ := Finset.card_eq_zero.mp hz
      have hEq : W = F := by
        apply Finset.Subset.antisymm hWF
        intro x hxF
        by_contra hxW
        have : x ∈ F \ W := Finset.mem_sdiff.mpr ⟨hxF, hxW⟩
        rw [hempty] at this
        simp at this
      exact hEq ▸ hg
  | succ n ih =>
      intro W hWF hg hdiff
      by_cases hEq : W = F
      · exact hEq ▸ hg
      · have hWne := hg.nonempty
        obtain ⟨A, hA, B, hBdiff, hlink⟩ := hns W hWF hWne hEq
        have hBnot : B ∉ W := (Finset.mem_sdiff.mp hBdiff).2
        have hsub : insert B W ⊆ F := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxW
          · exact (Finset.mem_sdiff.mp hBdiff).1
          · exact hWF hxW
        have hg' : ViableConnectedGrowth V (insert B W) :=
          ViableConnectedGrowth.insert hg hBnot ⟨A, hA, hlink⟩ (hvall _ hsub)
        have hdiffer : F \ insert B W = (F \ W).erase B := by
          ext x
          simp [Finset.mem_sdiff]
          aesop
        have hcard : (F \ insert B W).card ≤ n := by
          rw [hdiffer, Finset.card_erase_of_mem hBdiff]
          omega
        exact ih (insert B W) hsub hg' hcard

theorem viableConnectedGrowth_of_noSplit {F : Fam} (V : Fam → Prop)
    (hvall : ∀ W : Fam, W ⊆ F → V W)
    (hns : NoSplitConnected F) (hne : F.Nonempty) :
    ∃ B ∈ F, ViableConnectedGrowth V ({B} : Fam) ∧
      ViableConnectedGrowth V F := by
  classical
  rcases hne with ⟨B,hB⟩
  have hsub0 : ({B} : Fam) ⊆ F := by
    intro x hx
    simp at hx
    exact hx ▸ hB
  have hg0 : ViableConnectedGrowth V ({B} : Fam) :=
    ViableConnectedGrowth.singleton B (hvall _ hsub0)
  refine ⟨B, hB, hg0, ?_⟩
  exact extend_viable_connected_growth_aux F hns V hvall (F \ {B}).card {B}
    hsub0 hg0 (Nat.le_refl _)

theorem buildPath_of_viableConnectedGrowth {V : Fam → Prop} {H : Fam}
    (hg : ViableConnectedGrowth V H) : ∃ C : Fam, BuildPathFrom V C H := by
  induction hg with
  | singleton B hv =>
      exact ⟨{B}, BuildPathFrom.root hv⟩
  | insert hg hnot hlink hv ih =>
      rcases ih with ⟨C,hp⟩
      exact ⟨C, BuildPathFrom.insert hp hnot hv⟩


/-- Order-sensitive connectedness evidence as an inductive insertion property. -/
def InsertionConnected (W : Fam) : Prop :=
  ViableConnectedGrowth (fun _ => True) W

theorem forgetViability {V : Fam → Prop} {W : Fam}
    (hg : ViableConnectedGrowth V W) : InsertionConnected W := by
  induction hg with
  | singleton B hv =>
      exact ViableConnectedGrowth.singleton B trivial
  | insert hg hnot hlink hv ih =>
      exact ViableConnectedGrowth.insert ih hnot hlink trivial

def LocalForwardViable (W : Fam) : Prop :=
  smartViableSemantic W ∧ ReplicationCap5 W ∧ NoPairwiseSix W

def ForwardGeneratorViable (W : Fam) : Prop :=
  LocalForwardViable W ∧ InsertionConnected W


theorem noSplitConnected_of_insertionConnected {F : Fam}
    (hg : InsertionConnected F) : NoSplitConnected F := by
  classical
  induction hg with
  | singleton B hv =>
      intro U hUF hUne hUneF
      have hcard : U.card ≤ 1 := Finset.card_le_card hUF
      have hcardpos : 0 < U.card := Finset.card_pos.mpr hUne
      have hU : U = {B} := by
        apply Finset.Subset.antisymm hUF
        intro x hx
        simp at hx
        rcases hUne with ⟨y,hy⟩
        have hyB : y = B := by
          have : y ∈ ({B} : Fam) := hUF hy
          simpa using this
        rw [hx, ← hyB]
        exact hy
      exact False.elim (hUneF hU)
  | insert hg hnot hlink hv ih =>
      rename_i W B
      intro U hUF hUne hUneF
      by_cases hBU : B ∈ U
      · let U0 := U.erase B
        by_cases hU0empty : U0.Nonempty
        · by_cases hU0W : U0 = W
          · -- then complement has nothing outside U, contradicting properness of U
            have hUeq : U = insert B W := by
              ext x
              by_cases hxB : x = B
              · simp [hxB, hBU]
              · have : x ∈ U0 ↔ x ∈ W := by rw [hU0W]
                simp [U0, hxB] at this
                simp [this, hxB]
            exact (hUneF hUeq).elim
          · have hU0sub : U0 ⊆ W := by
              intro x hx
              have hxU : x ∈ U := Finset.mem_erase.mp hx |>.2
              have hxins : x ∈ insert B W := hUF hxU
              rcases Finset.mem_insert.mp hxins with rfl | hxW
              · exact False.elim ((Finset.mem_erase.mp hx).1 rfl)
              · exact hxW
            have hU0ne : U0 ≠ W := hU0W
            obtain ⟨A,hA0,C,hCdiff,hAC⟩ := ih U0 hU0sub hU0empty hU0ne
            have hAU : A ∈ U := by
              have hAerase : A ∈ U.erase B := hA0
              exact Finset.mem_erase.mp hAerase |>.2
            have hCcomp : C ∈ insert B W \ U := by
              have hCW : C ∈ W := (Finset.mem_sdiff.mp hCdiff).1
              have hCU : C ∉ U := by
                intro hCU
                have hCU0 : C ∈ U0 := by
                  have hCB : C ≠ B := by
                    intro hceq
                    exact hnot (hceq ▸ hCW)
                  exact Finset.mem_erase.mpr ⟨hCB, hCU⟩
                exact (Finset.mem_sdiff.mp hCdiff).2 hCU0
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hCW, hCU⟩
            exact ⟨A,hAU,C,hCcomp,hAC⟩
        · -- U0 empty means U={B}; the insertion link crosses to W
          have hUsingle : U = {B} := by
            apply Finset.Subset.antisymm
            · intro x hxU
              by_cases hxB : x = B
              · simp [hxB]
              · have hx0 : x ∈ U0 := Finset.mem_erase.mpr ⟨hxB, hxU⟩
                exact False.elim (hU0empty ⟨x,hx0⟩)
            · intro x hx
              simp at hx
              exact hx.symm ▸ hBU
          have hWcomp : W ⊆ insert B W \ U := by
            intro x hxW
            have hxU : x ∉ U := by
              rw [hUsingle]
              simp
              intro hxB
              exact hnot (hxB ▸ hxW)
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hxW, hxU⟩
          rcases hlink with ⟨A,hA,hlinkAB⟩
          exact ⟨B,hBU,A,hWcomp hA,by
            rcases hlinkAB with ⟨x,hx⟩
            exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mp hx|>.2, Finset.mem_inter.mp hx|>.1⟩⟩⟩
      · -- U is contained in the old connected prefix
        have hUsub : U ⊆ W := by
          intro x hxU
          have hxins : x ∈ insert B W := hUF hxU
          rcases Finset.mem_insert.mp hxins with rfl | hxW
          · exact False.elim (hBU hxU)
          · exact hxW
        by_cases hUW : U = W
        · -- the new block is the only outside vertex and is linked back
          have hBcomp : B ∈ insert B W \ U := by
            have hBnotU : B ∉ U := by
              rw [hUW]
              exact hnot
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self B W, hBnotU⟩
          rcases hlink with ⟨A,hA,hlinkAB⟩
          have hAinU : A ∈ U := by
            rw [hUW]
            exact hA
          exact ⟨A,hAinU,B,hBcomp,hlinkAB⟩
        · obtain ⟨A,hA,C,hCdiff,hAC⟩ := ih U hUsub hUne hUW
          have hCcomp : C ∈ insert B W \ U := by
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hCdiff).1,
              (Finset.mem_sdiff.mp hCdiff).2⟩
          exact ⟨A,hA,C,hCcomp,hAC⟩


theorem insertionConnected_of_noSplit {F : Fam}
    (hns : NoSplitConnected F) (hne : F.Nonempty) : InsertionConnected F := by
  classical
  have hvall : ∀ W : Fam, W ⊆ F → (fun _ => True) W := fun _ _ => trivial
  obtain ⟨B, hB, hg0, hgF⟩ := viableConnectedGrowth_of_noSplit (fun _ => True) hvall hns hne
  exact hgF

theorem insertionConnected_iff_noSplitConnected {F : Fam} (hne : F.Nonempty) :
    InsertionConnected F ↔ NoSplitConnected F :=
  ⟨noSplitConnected_of_insertionConnected, fun hns => insertionConnected_of_noSplit hns hne⟩


/-- A growth witness is stronger than its viability predicate: every inserted
prefix is both viable and insertion-connected. -/
theorem buildPath_viable_with_insertion {V : Fam → Prop} {H : Fam}
    (hg : ViableConnectedGrowth V H) :
    ∃ C : Fam, BuildPathFrom (fun W => V W ∧ InsertionConnected W) C H := by
  induction hg with
  | singleton B hv =>
      exact ⟨{B}, BuildPathFrom.root ⟨hv, ViableConnectedGrowth.singleton B trivial⟩⟩
  | insert hg hnot hlink hv ih =>
      rename_i W B
      rcases ih with ⟨C,hp⟩
      have hcon : InsertionConnected (insert B W) :=
        ViableConnectedGrowth.insert (forgetViability hg) hnot hlink trivial
      exact ⟨C, BuildPathFrom.insert hp hnot ⟨hv,hcon⟩⟩

theorem exists_buildPath_smartViable_of_vertexCritical {H : Fam}
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hcost : costF H ≤ 23) (hdepth : H.card ≤ 11)
    (hcrit : VertexCritical6 H) :
    ∃ C : Fam, BuildPathFrom smartViableSemantic C H := by
  classical
  have hns := noSplitConnected_of_vertexCritical hcrit
  have hneType := graph_nonempty_of_not_colorable hcrit.1
  rcases hneType with ⟨A⟩
  have hne : H.Nonempty := ⟨A.1, A.2⟩
  have hvall : ∀ W : Fam, W ⊆ H → smartViableSemantic W := by
    intro W hWH
    exact smartViableSemantic_of_critical_completion hWH hsz hcost hdepth hcrit
  obtain ⟨B, hB, hg0, hgF⟩ :=
    viableConnectedGrowth_of_noSplit smartViableSemantic hvall hns hne
  exact buildPath_of_viableConnectedGrowth hgF

theorem exists_buildPath_forwardGeneratorViable_of_vertexCritical {H : Fam}
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hcost : costF H ≤ 23) (hdepth : H.card ≤ 11)
    (hcrit : VertexCritical6 H) (h6 : NoPairwiseSix H) :
    ∃ C : Fam, BuildPathFrom ForwardGeneratorViable C H := by
  classical
  have hns := noSplitConnected_of_vertexCritical hcrit
  have hneType := graph_nonempty_of_not_colorable hcrit.1
  rcases hneType with ⟨A⟩
  have hne : H.Nonempty := ⟨A.1, A.2⟩
  have hvall : ∀ W : Fam, W ⊆ H → LocalForwardViable W := by
    intro W hWH
    have h6W := noPairwiseSix_mono hWH h6
    exact ⟨smartViableSemantic_of_critical_completion hWH hsz hcost hdepth hcrit,
      replicationCap5_of_noPairwiseSix h6W, h6W⟩
  obtain ⟨B, hB, hg0, hgF⟩ :=
    viableConnectedGrowth_of_noSplit LocalForwardViable hvall hns hne
  show ∃ C : Fam, BuildPathFrom (fun W => LocalForwardViable W ∧ InsertionConnected W) C H
  exact buildPath_viable_with_insertion hgF


/-! ### Executable-format specification layer -/

/-- Decode a row of sorted 13-bit masks as a block family. -/
def stateOfMasks (ms : List ℕ) : Fam :=
  (ms.map (decode 13)).toFinset


/-- Completion-relative step closure.  Unlike `ForwardStepClosed`, the certificate is
allowed to use the fact that the child is embedded in a fixed critical completion `H`.
This is essential for capacity/dead-end prunes: a colorable dead child need not carry a
coloring witness, because it cannot be a strict prefix of `H`; if it equals `H`, terminal
completeness must represent it. -/
def ForwardCompletionStepClosed (ι : Type*) (states : ι → Fam)
    (L : Fam → Finset (Fin 13) → Prop) : Prop :=
  ∀ i (e : Fin 13 ≃ Fin 13) W B H,
    states i = img e W → L W B → B ∉ W →
    ForwardGeneratorViable (insert B W) → insert B W ⊆ H →
    (∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5) → costF H ≤ 23 → H.card ≤ 11 →
    VertexCritical6 H → NoPairwiseSix H →
    ∃ i' e', states i' = img e' (insert B W)

theorem forward_reach_completion_aux {ι : Type*} (states : ι → Fam)
    {L : Fam → Finset (Fin 13) → Prop}
    (hclosed : ForwardCompletionStepClosed ι states L)
    {C X H : Fam} {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 C)
    (hpath : BuildPathFrom ForwardGeneratorViable C X)
    (hlegal : ∀ W B, BuildPathFrom ForwardGeneratorViable C W → B ∉ W →
      ForwardGeneratorViable (insert B W) → L W B)
    (hXH : X ⊆ H)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hcost : costF H ≤ 23) (hdepth : H.card ≤ 11)
    (hcrit : VertexCritical6 H) (h6 : NoPairwiseSix H) :
    ∃ i e, states i = img e X := by
  classical
  induction hpath with
  | root hv =>
      exact ⟨i0, e0, hroot⟩
  | insert hpath hnot hv ih =>
      rename_i W B
      have hWH : W ⊆ H := fun A hA => hXH (Finset.mem_insert_of_mem hA)
      obtain ⟨i, e, hi⟩ := ih hWH
      obtain ⟨i', e', hi'⟩ := hclosed i e W B H hi
        (hlegal _ _ hpath hnot hv) hnot hv hXH hsz hcost hdepth hcrit h6
      exact ⟨i', e', hi'⟩

/-- Reachability using only completion-relative no-omission. -/
theorem forward_reach_completion_of_stepClosed {ι : Type*} (states : ι → Fam)
    {L : Fam → Finset (Fin 13) → Prop}
    (hclosed : ForwardCompletionStepClosed ι states L)
    {C H : Fam} {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 C)
    (hpath : BuildPathFrom ForwardGeneratorViable C H)
    (hlegal : ∀ W B, BuildPathFrom ForwardGeneratorViable C W → B ∉ W →
      ForwardGeneratorViable (insert B W) → L W B)
    (hsz : ∀ U ∈ H, 3 ≤ U.card ∧ U.card ≤ 5)
    (hcost : costF H ≤ 23) (hdepth : H.card ≤ 11)
    (hcrit : VertexCritical6 H) (h6 : NoPairwiseSix H) :
    ∃ i e, states i = img e H :=
  forward_reach_completion_aux states hclosed hroot hpath hlegal (Finset.Subset.refl H)
    hsz hcost hdepth hcrit h6

/-! ### Positive/negative child disposition interface

A transition certificate does not need to decide viability exactly.  For every legal
insertion it may either positively represent the child, or positively exhibit one of the
semantic violations below.  This is the precise positive-only no-omission interface. -/

def RepresentedState (ι : Type*) (states : ι → Fam) (X : Fam) : Prop :=
  ∃ i e, states i = img e X

def ChildDisposition (ι : Type*) (states : ι → Fam) (X : Fam) : Prop :=
  RepresentedState ι states X ∨ ¬ ForwardGeneratorViable X

theorem forwardCompletionStepClosed_of_childDispositions {ι : Type*} (states : ι → Fam)
    {L : Fam → Finset (Fin 13) → Prop}
    (hdis : ∀ i (e : Fin 13 ≃ Fin 13) W B,
      states i = img e W → L W B → B ∉ W → ChildDisposition ι states (insert B W)) :
    ForwardCompletionStepClosed ι states L := by
  intro i e W B H hi hlegal hnot hv hsub hsz hcost hdepth hcrit h6
  rcases hdis i e W B hi hlegal hnot with hrep | hnpos
  · exact hrep
  · exact False.elim (hnpos hv)

theorem not_forwardGeneratorViable_of_not_insertionConnected {F : Fam}
    (h : ¬ InsertionConnected F) : ¬ ForwardGeneratorViable F := by
  intro hv
  exact h hv.2

theorem not_forwardGeneratorViable_of_replicationBreach {F : Fam} {v : Fin 13}
    (h : 5 < (F.filter fun B => v ∈ B).card) : ¬ ForwardGeneratorViable F := by
  intro hv
  exact (Nat.not_lt_of_ge (hv.1.2.1 v)) h

theorem not_forwardGeneratorViable_of_pairwiseSix {F : Fam}
    (h : ∃ S : Fam, S ⊆ F ∧ S.card = 6 ∧ PairwiseIntersecting S) :
    ¬ ForwardGeneratorViable F := by
  intro hv
  exact hv.1.2.2 h

theorem not_forwardGeneratorViable_of_degreeBreach {F : Fam} {A : Finset (Fin 13)}
    (hA : A ∈ F) (h : intersectionDegree F A + remainingCapacity F < 5) :
    ¬ ForwardGeneratorViable F := by
  intro hv
  have hd := hv.1.1.2.2.1 A hA
  omega

theorem not_chromaticHorizonOK_of_lowColorable {F : Fam}
    (hr : remainingCapacity F < 5) (hc : ColorableK F (5 - remainingCapacity F)) :
    ¬ chromaticHorizonOK F := by
  intro hhor
  have hle : 5 - remainingCapacity F ≤ 5 := by omega
  have h5 : ColorableK F 5 := colorable_mono hle hc
  rcases hhor with hnc | hr5 | hnlow
  · exact hnc h5
  · omega
  · exact hnlow hc

theorem not_forwardGeneratorViable_of_lowColorable {F : Fam}
    (hr : remainingCapacity F < 5) (hc : ColorableK F (5 - remainingCapacity F)) :
    ¬ ForwardGeneratorViable F := by
  intro hv
  exact not_chromaticHorizonOK_of_lowColorable hr hc hv.1.1.2.2.2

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
#print axioms legal_step_of_completion
#print axioms replicationCap5_of_noPairwiseSix
#print axioms exactH4_largeCost_le23
#print axioms extension_at_most_one_triple
#print axioms intersectionGraph_connected_of_vertexCritical
#print axioms noSplitConnected_of_vertexCritical
#print axioms viableConnectedGrowth_of_noSplit
#print axioms buildPath_of_viableConnectedGrowth
#print axioms exists_buildPath_smartViable_of_vertexCritical
#print axioms buildPath_viable_with_insertion
#print axioms insertionConnected_iff_noSplitConnected
#print axioms exists_buildPath_forwardGeneratorViable_of_vertexCritical
#print axioms largeRowColorOK_sound
#print axioms isoRowOK_sound

end E19LowcliqueForwardReflection
