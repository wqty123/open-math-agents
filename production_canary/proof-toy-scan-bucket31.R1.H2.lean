import OMAReductions.R_toy_scan_bucket31_R1
import Mathlib

-- module SizeInterMaximality

namespace SizeInterMaximality

variable {V : Type} [DecidableEq V]
open scoped Classical in

def Intersects (a b : Finset V) : Prop := (a ∩ b).Nonempty

instance decIntersects (a b : Finset V) : Decidable (Intersects a b) := by
  unfold Intersects
  infer_instance

theorem intersects_comm (a b : Finset V) : Intersects a b ↔ Intersects b a := by
  unfold Intersects
  rw [Finset.inter_comm]

def interCount (F : Finset (Finset V)) (L : Finset V) : Nat :=
  ∑ m ∈ F, (if m ≠ L ∧ Intersects m L then 1 else 0)

theorem interCount_insert_self (F : Finset (Finset V)) (x : Finset V) (hx : x ∉ F) :
    interCount (insert x F) x = interCount F x := by
  unfold interCount
  rw [Finset.sum_insert hx]
  have hxterm : (if x ≠ x ∧ Intersects x x then 1 else 0) = 0 := by simp
  rw [hxterm, zero_add]

theorem interCount_insert_other (F : Finset (Finset V)) (x m : Finset V)
    (hx : x ∉ F) (hm : m ∈ F) :
    interCount (insert x F) m =
      interCount F m + (if Intersects m x then 1 else 0) := by
  have hxm : x ≠ m := by
    intro h
    subst h
    exact hx hm
  unfold interCount
  rw [Finset.sum_insert hx]
  have hterm : (if x ≠ m ∧ Intersects x m then 1 else 0) =
      (if Intersects m x then 1 else 0) := by
    by_cases hix : Intersects m x
    · have hxi : Intersects x m := (intersects_comm m x).mp hix
      simp [hxm, hix, hxi]
    · have hxi : ¬ Intersects x m := by
        intro h
        exact hix ((intersects_comm x m).mp h)
      simp [hix, hxi]
  rw [hterm]
  omega

def SizeDominates (F : Finset (Finset V)) (x : Finset V) : Prop :=
  ∀ m ∈ F, m.card ≤ x.card

def TiedPass (F : Finset (Finset V)) (x : Finset V) : Prop :=
  ∀ m ∈ F, m.card = x.card →
    interCount F x ≥ interCount F m + (if Intersects m x then 1 else 0)

def MaximalSI (H : Finset (Finset V)) (x : Finset V) : Prop :=
  x ∈ H ∧
    (∀ m ∈ H, m.card ≤ x.card) ∧
    (∀ m ∈ H, m.card = x.card → interCount H m ≤ interCount H x)



theorem pass_iff_maximalSI_insert (F : Finset (Finset V)) (x : Finset V) (hx : x ∉ F) :
    SizeDominates F x ∧ TiedPass F x ↔ MaximalSI (insert x F) x := by
  constructor
  · rintro ⟨hsz, htie⟩
    constructor
    · exact Finset.mem_insert_self x F
    constructor
    · intro m hm
      rw [Finset.mem_insert] at hm
      cases hm with
      | inl hmx =>
          rw [hmx]
      | inr hmF => exact hsz m hmF
    · intro m hm hcard
      rw [Finset.mem_insert] at hm
      cases hm with
      | inl hmx =>
          rw [hmx]
      | inr hmF =>
          have hxself := interCount_insert_self F x hx
          have hother := interCount_insert_other F x m hx hmF
          have ht := htie m hmF hcard
          rw [hxself, hother]
          exact ht
  · intro hmax
    rcases hmax with ⟨hxH, hszH, htieH⟩
    constructor
    · intro m hmF
      exact hszH m (Finset.mem_insert_of_mem hmF)
    · intro m hmF hcard
      have hxself := interCount_insert_self F x hx
      have hother := interCount_insert_other F x m hx hmF
      have ht := htieH m (Finset.mem_insert_of_mem hmF) hcard
      rw [hxself, hother] at ht
      exact ht

theorem exists_maximalSI (H : Finset (Finset V)) (hn : H.Nonempty) :
    ∃ x, MaximalSI H x := by
  obtain ⟨a, haH, hmaxcard⟩ := Finset.exists_max_image H (fun m : Finset V => m.card) hn
  let T := H.filter (fun m => m.card = a.card)
  have hTnon : T.Nonempty := by
    refine ⟨a, ?_⟩
    simp [T, haH]
  obtain ⟨x, hxT, hmaxcnt⟩ := Finset.exists_max_image T (fun m => interCount H m) hTnon
  have hxH : x ∈ H := (Finset.mem_filter.mp hxT).1
  have hxcard : x.card = a.card := (Finset.mem_filter.mp hxT).2
  refine ⟨x, hxH, ?_, ?_⟩
  · intro m hm
    have hmle : m.card ≤ a.card := hmaxcard m hm
    omega
  · intro m hm hcard
    have hmT : m ∈ T := by
      simp [T, hm]
      omega
    exact hmaxcnt m hmT



end SizeInterMaximality

-- module PermutationAction

namespace PermutationAction

variable {V : Type} [DecidableEq V]
open SizeInterMaximality

def permLine (π : Equiv.Perm V) (L : Finset V) : Finset V :=
  L.image π

def permFamily (π : Equiv.Perm V) (F : Finset (Finset V)) : Finset (Finset V) :=
  F.image (permLine π)

theorem permLine_injective (π : Equiv.Perm V) : Function.Injective (permLine π) := by
  intro a b h
  unfold permLine at h
  exact (Finset.image_injective π.injective).eq_iff.mp h

theorem mem_permFamily (π : Equiv.Perm V) (F : Finset (Finset V)) (M : Finset V) :
    M ∈ permFamily π F ↔ ∃ m ∈ F, permLine π m = M := by
  simp [permFamily]

theorem permLine_card (π : Equiv.Perm V) (L : Finset V) :
    (permLine π L).card = L.card := by
  unfold permLine
  exact Finset.card_image_of_injective L π.injective

theorem permFamily_insert (π : Equiv.Perm V) (F : Finset (Finset V)) (x : Finset V) :
    permFamily π (insert x F) = insert (permLine π x) (permFamily π F) := by
  simp [permFamily]

theorem permLine_inter (π : Equiv.Perm V) (a b : Finset V) :
    permLine π a ∩ permLine π b = permLine π (a ∩ b) := by
  unfold permLine
  rw [Finset.image_inter a b π.injective]

theorem intersects_permLine_iff (π : Equiv.Perm V) (a b : Finset V) :
    Intersects (permLine π a) (permLine π b) ↔ Intersects a b := by
  unfold Intersects
  rw [permLine_inter]
  constructor
  · intro h
    rcases h with ⟨y, hy⟩
    rw [permLine, Finset.mem_image] at hy
    rcases hy with ⟨x, hx, hxy⟩
    exact ⟨x, hx⟩
  · intro h
    rcases h with ⟨x, hx⟩
    exact ⟨π x, Finset.mem_image_of_mem π hx⟩

theorem interCount_permLine (π : Equiv.Perm V) (F : Finset (Finset V)) (L : Finset V) :
    interCount (permFamily π F) (permLine π L) = interCount F L := by
  unfold interCount permFamily
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro m hm
    have hinj := permLine_injective π
    by_cases hne : m = L
    · subst hne
      simp
    · have hne2 : permLine π m ≠ permLine π L := by
        intro h
        exact hne (hinj h)
      have hi := intersects_permLine_iff π m L
      by_cases hint : Intersects m L
      · have hint2 : Intersects (permLine π m) (permLine π L) := (intersects_permLine_iff π m L).mpr hint
        simp [hne, hne2, hint, hint2]
      · have hint2 : ¬ Intersects (permLine π m) (permLine π L) := by
          intro h
          exact hint ((intersects_permLine_iff π m L).mp h)
        simp [hne, hne2, hint, hint2]
  · intro x hx y hy hxy
    exact permLine_injective π hxy

theorem maximalSI_permLine (π : Equiv.Perm V) (H : Finset (Finset V)) (x : Finset V) :
    MaximalSI H x ↔ MaximalSI (permFamily π H) (permLine π x) := by
  constructor
  · intro hx
    rcases hx with ⟨hxH, hsz, hcnt⟩
    constructor
    · exact Finset.mem_image_of_mem (permLine π) hxH
    constructor
    · intro M hM
      rw [mem_permFamily] at hM
      rcases hM with ⟨m, hm, rfl⟩
      rw [permLine_card, permLine_card]
      exact hsz m hm
    · intro M hM hcard
      rw [mem_permFamily] at hM
      rcases hM with ⟨m, hm, rfl⟩
      rw [interCount_permLine, interCount_permLine]
      apply hcnt m hm
      rw [permLine_card, permLine_card] at hcard
      exact hcard
  · intro hx
    rcases hx with ⟨hxH, hsz, hcnt⟩
    rw [mem_permFamily] at hxH
    rcases hxH with ⟨x0, hx0H, hx0eq⟩
    have hx_eq : x0 = x := permLine_injective π hx0eq
    subst x0
    constructor
    · exact hx0H
    constructor
    · intro m hm
      have hpm : permLine π m ∈ permFamily π H := Finset.mem_image_of_mem (permLine π) hm
      have hz := hsz (permLine π m) hpm
      rw [permLine_card, permLine_card] at hz
      exact hz
    · intro m hm hcard
      have hpm : permLine π m ∈ permFamily π H := Finset.mem_image_of_mem (permLine π) hm
      have hcardp : (permLine π m).card = (permLine π x).card := by
        rw [permLine_card, permLine_card, hcard]
      have hz := hcnt (permLine π m) hpm hcardp
      rw [interCount_permLine, interCount_permLine] at hz
      exact hz



theorem permLine_comp (π σ : Equiv.Perm V) (L : Finset V) :
    permLine (π * σ) L = permLine π (permLine σ L) := by
  ext v
  simp [permLine]

theorem permLine_symm_left (π : Equiv.Perm V) (L : Finset V) :
    permLine π (permLine π.symm L) = L := by
  ext v
  simp [permLine]

theorem permLine_symm_right (π : Equiv.Perm V) (L : Finset V) :
    permLine π.symm (permLine π L) = L := by
  ext v
  simp [permLine]

theorem permFamily_comp (π σ : Equiv.Perm V) (F : Finset (Finset V)) :
    permFamily (π * σ) F = permFamily π (permFamily σ F) := by
  ext L
  simp [permFamily, permLine_comp]


theorem permLine_one (L : Finset V) : permLine 1 L = L := by
  ext v
  simp [permLine]


theorem permFamily_one (F : Finset (Finset V)) : permFamily 1 F = F := by
  unfold permFamily
  calc
    Finset.image (permLine 1) F = Finset.image id F := by
      apply Finset.image_congr
      intro x hx
      exact permLine_one x
    _ = F := Finset.image_id

theorem permFamily_symm_left (π : Equiv.Perm V) (F : Finset (Finset V)) :
    permFamily π (permFamily π.symm F) = F := by
  rw [← permFamily_comp]
  change permFamily (π * π⁻¹) F = F
  rw [mul_inv_cancel]
  rw [permFamily_one]

theorem permFamily_symm_right (π : Equiv.Perm V) (F : Finset (Finset V)) :
    permFamily π.symm (permFamily π F) = F := by
  rw [← permFamily_comp]
  change permFamily (π⁻¹ * π) F = F
  rw [inv_mul_cancel]
  rw [permFamily_one]


end PermutationAction

-- module BiglineFamilyBasic

namespace BiglineFamilyBasic

variable {V : Type} [DecidableEq V]
open PermutationAction


def lineCost (L : Finset V) : Nat :=
  L.card * (L.card - 1) / 2 - 1

def familyCost (F : Finset (Finset V)) : Nat :=
  F.sum lineCost


def LinearFamily (F : Finset (Finset V)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1


def SizeRange (F : Finset (Finset V)) : Prop :=
  ∀ L ∈ F, 3 ≤ L.card ∧ L.card ≤ 5

theorem lineCost_permLine (π : Equiv.Perm V) (L : Finset V) :
    lineCost (permLine π L) = lineCost L := by
  unfold lineCost
  rw [permLine_card]

theorem familyCost_permFamily (π : Equiv.Perm V) (F : Finset (Finset V)) :
    familyCost (permFamily π F) = familyCost F := by
  unfold familyCost permFamily
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x hx
    exact lineCost_permLine π x
  · intro x hx y hy hxy
    exact permLine_injective π hxy

theorem familyCost_erase_le (F : Finset (Finset V)) (x : Finset V) :
    familyCost (F.erase x) ≤ familyCost F := by
  unfold familyCost
  exact Finset.sum_le_sum_of_subset (Finset.erase_subset x F)

theorem permLine_inter_card (π : Equiv.Perm V) (a b : Finset V) :
    (permLine π a ∩ permLine π b).card = (a ∩ b).card := by
  rw [permLine_inter]
  exact permLine_card π (a ∩ b)

theorem linearFamily_permFamily_of_linear (π : Equiv.Perm V) (F : Finset (Finset V))
    (h : LinearFamily F) : LinearFamily (permFamily π F) := by
  intro A hA B hB hne
  rw [mem_permFamily] at hA hB
  rcases hA with ⟨a, ha, rfl⟩
  rcases hB with ⟨b, hb, rfl⟩
  rw [permLine_inter_card]
  apply h a ha b hb
  intro hab
  apply hne
  rw [hab]

theorem linearFamily_permFamily_iff (π : Equiv.Perm V) (F : Finset (Finset V)) :
    LinearFamily (permFamily π F) ↔ LinearFamily F := by
  constructor
  · intro h
    have hback := linearFamily_permFamily_of_linear π.symm (permFamily π F) h
    rwa [permFamily_symm_right] at hback
  · intro h
    exact linearFamily_permFamily_of_linear π F h

theorem sizeRange_permFamily_of_range (π : Equiv.Perm V) (F : Finset (Finset V))
    (h : SizeRange F) : SizeRange (permFamily π F) := by
  intro A hA
  rw [mem_permFamily] at hA
  rcases hA with ⟨a, ha, rfl⟩
  rw [permLine_card]
  exact h a ha

theorem sizeRange_permFamily_iff (π : Equiv.Perm V) (F : Finset (Finset V)) :
    SizeRange (permFamily π F) ↔ SizeRange F := by
  constructor
  · intro h
    have hback := sizeRange_permFamily_of_range π.symm (permFamily π F) h
    rwa [permFamily_symm_right] at hback
  · intro h
    exact sizeRange_permFamily_of_range π F h





def ValidBigline (F : Finset (Finset V)) : Prop :=
  SizeRange F ∧ LinearFamily F ∧ familyCost F ≤ 23

theorem linearFamily_erase (F : Finset (Finset V)) (x : Finset V) :
    LinearFamily F → LinearFamily (F.erase x) := by
  intro h a ha b hb hne
  exact h a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne

theorem sizeRange_erase (F : Finset (Finset V)) (x : Finset V) :
    SizeRange F → SizeRange (F.erase x) := by
  intro h L hL
  exact h L (Finset.mem_of_mem_erase hL)

theorem validBigline_erase (H : Finset (Finset V)) (x : Finset V) :
    ValidBigline H → ValidBigline (H.erase x) := by
  intro hv
  rcases hv with ⟨hsz, hlin, hcost⟩
  exact ⟨sizeRange_erase H x hsz, linearFamily_erase H x hlin,
    (familyCost_erase_le H x).trans hcost⟩

theorem validBigline_permFamily_iff (π : Equiv.Perm V) (F : Finset (Finset V)) :
    ValidBigline (permFamily π F) ↔ ValidBigline F := by
  unfold ValidBigline
  rw [sizeRange_permFamily_iff, linearFamily_permFamily_iff, familyCost_permFamily]

theorem familyCost_insert (F : Finset (Finset V)) (x : Finset V) (hx : x ∉ F) :
    familyCost (insert x F) = lineCost x + familyCost F := by
  unfold familyCost
  exact Finset.sum_insert hx

theorem validBigline_insert (F : Finset (Finset V)) (x : Finset V)
    (hxnot : x ∉ F)
    (hxsz : 3 ≤ x.card ∧ x.card ≤ 5)
    (hv : ValidBigline F)
    (hpair : ∀ m ∈ F, (x ∩ m).card ≤ 1)
    (hcost : lineCost x + familyCost F ≤ 23) :
    ValidBigline (insert x F) := by
  rcases hv with ⟨hsz, hlin, hfcost⟩
  constructor
  · intro L hL
    rw [Finset.mem_insert] at hL
    rcases hL with rfl | hL
    · exact hxsz
    · exact hsz L hL
  constructor
  · intro a ha b hb hne
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | haF <;> rcases hb with rfl | hbF
    · exact absurd rfl hne
    · exact hpair b hbF
    · rw [Finset.inter_comm]
      exact hpair a haF
    · exact hlin a haF b hbF hne
  · rw [familyCost_insert F x hxnot]
    exact hcost

theorem lineCost_ge_two_of_size_range (L : Finset V) (h3 : 3 ≤ L.card) (h5 : L.card ≤ 5) :
    2 ≤ lineCost L := by
  unfold lineCost
  have hsub : 2 ≤ L.card - 1 := by omega
  have hsq : 3 * 2 ≤ L.card * (L.card - 1) := by
    exact Nat.mul_le_mul h3 hsub
  have hdiv : 3 ≤ L.card * (L.card - 1) / 2 := by
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hsq
  omega

theorem two_mul_card_le_familyCost (F : Finset (Finset V)) (h : SizeRange F) :
    2 * F.card ≤ familyCost F := by
  unfold familyCost
  calc
    2 * F.card = ∑ _L ∈ F, 2 := by
      rw [Finset.sum_const]
      simp [Nat.nsmul_eq_mul]
      omega
    _ ≤ ∑ L ∈ F, lineCost L := by
      apply Finset.sum_le_sum
      intro L hL
      exact lineCost_ge_two_of_size_range L (h L hL).1 (h L hL).2

theorem card_le_eleven_of_validBigline (F : Finset (Finset V)) (h : ValidBigline F) :
    F.card ≤ 11 := by
  rcases h with ⟨hsz, _hlin, hcost⟩
  have h2 := two_mul_card_le_familyCost F hsz
  omega





end BiglineFamilyBasic

-- module SizeInterScanSemantics

namespace SizeInterScanSemantics

variable {V : Type} [DecidableEq V]
open BiglineFamilyBasic SizeInterMaximality





structure ScanInsertionOK (Fset : Finset (Finset V)) (x : Finset V) : Prop where
  notMem : x ∉ Fset
  sizeOk : 3 ≤ x.card ∧ x.card ≤ 5
  pairLegal : ∀ m ∈ Fset, (x ∩ m).card ≤ 1
  costOk : lineCost x + familyCost Fset ≤ 23
  sizeMax : SizeDominates Fset x
  tiedPass : TiedPass Fset x




theorem valid_and_maximal_of_scanInsertionOK
    {Fset : Finset (Finset V)} {x : Finset V}
    (hparent : ValidBigline Fset) (h : ScanInsertionOK Fset x) :
    ValidBigline (insert x Fset) ∧ MaximalSI (insert x Fset) x := by
  constructor
  · exact validBigline_insert Fset x h.notMem h.sizeOk hparent h.pairLegal h.costOk
  · exact (pass_iff_maximalSI_insert Fset x h.notMem).mp ⟨h.sizeMax, h.tiedPass⟩



theorem scanInsertionOK_of_valid_and_maximal
    {Fset : Finset (Finset V)} {x : Finset V}
    (hparent : ValidBigline Fset) (hxnot : x ∉ Fset)
    (hvalid : ValidBigline (insert x Fset))
    (hmax : MaximalSI (insert x Fset) x) :
    ScanInsertionOK Fset x := by
  rcases hvalid with ⟨hsz, hlin, hcostins⟩
  have hxsize : 3 ≤ x.card ∧ x.card ≤ 5 :=
    hsz x (Finset.mem_insert_self x Fset)
  have hpair : ∀ m ∈ Fset, (x ∩ m).card ≤ 1 := by
    intro m hm
    have hne : x ≠ m := by
      intro h
      subst h
      exact hxnot hm
    exact hlin x (Finset.mem_insert_self x Fset) m (Finset.mem_insert_of_mem hm) hne
  have hcost : lineCost x + familyCost Fset ≤ 23 := by
    rwa [familyCost_insert Fset x hxnot] at hcostins
  have hpass : SizeDominates Fset x ∧ TiedPass Fset x :=
    (pass_iff_maximalSI_insert Fset x hxnot).mpr hmax
  exact ⟨hxnot, hxsize, hpair, hcost, hpass.1, hpass.2⟩

theorem scanInsertionOK_iff_valid_and_maximal
    {Fset : Finset (Finset V)} {x : Finset V}
    (hparent : ValidBigline Fset) (hxnot : x ∉ Fset) :
    ScanInsertionOK Fset x ↔
      ValidBigline (insert x Fset) ∧ MaximalSI (insert x Fset) x := by
  constructor
  · exact valid_and_maximal_of_scanInsertionOK hparent
  · rintro ⟨hv, hm⟩
    exact scanInsertionOK_of_valid_and_maximal hparent hxnot hv hm



theorem scanInsertionOK_of_no_tied
    {Fset : Finset (Finset V)} {x : Finset V}
    (hxnot : x ∉ Fset)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hpairLegal : ∀ m ∈ Fset, (x ∩ m).card ≤ 1)
    (hcostOk : lineCost x + familyCost Fset ≤ 23)
    (hsizeMax : SizeDominates Fset x)
    (hnoTied : ∀ m ∈ Fset, m.card ≠ x.card) :
    ScanInsertionOK Fset x := by
  exact {
    notMem := hxnot
    sizeOk := hsizeOk
    pairLegal := hpairLegal
    costOk := hcostOk
    sizeMax := hsizeMax
    tiedPass := by
      intro m hm hcard
      exact False.elim (hnoTied m hm hcard)
  }


theorem lineCost_ge_two_of_size_range {V : Type} [DecidableEq V] (x : Finset V)
    (h3 : 3 ≤ x.card) (h5 : x.card ≤ 5) : 2 ≤ lineCost x := by
  have hc : x.card = 3 ∨ x.card = 4 ∨ x.card = 5 := by omega
  rcases hc with h | h | h <;> simp only [lineCost] <;> rw [h] <;> omega



theorem not_scanInsertionOK_of_familyCost_ge22
    {V : Type} [DecidableEq V] {Fset : Finset (Finset V)} {x : Finset V}
    (hcostF : 22 ≤ familyCost Fset) :
    ¬ ScanInsertionOK Fset x := by
  intro h
  have hx := lineCost_ge_two_of_size_range x h.sizeOk.1 h.sizeOk.2
  have hle := h.costOk
  omega




end SizeInterScanSemantics

-- module E19m.TerminalCompute






namespace E19Atomic

def clear (m : Nat) : Nat := m &&& (m-1)

def pos (w i : Nat) : Nat := (w >>> (5*i)) % 32

def permOK (n w : Nat) : Bool :=
  (List.range n).all fun i => pos w i < n &&
    (List.range n).all (fun j => i == j || pos w i != pos w j)

def fits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => clear (b &&& u) == 0)

def colorOK (n : Nat) (blocks : List Nat) (groups : List (List Nat)) : Bool :=
  let assigned (a : Nat) := groups.any fun g => g.contains a
  decide (groups.length ≤ n) &&
    groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
    blocks.all assigned &&
    (List.range n).all (fun j => (List.range j).all fun i =>
      let pair := 2^i ||| 2^j
      !(fits blocks pair) || assigned pair)

def ovMask (e : Nat × Nat × Nat) : Nat := (1 <<< e.1) ||| (1 <<< e.2.1)

def ovLookupMask : List (Nat × Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | e :: es, m => if ovMask e = m then some e.2.2 else ovLookupMask es m

def largeElems (blocks : List Nat) (packed c : Nat) : List Nat :=
  blocks.zipIdx.filterMap fun bp =>
    if pos packed bp.2 = c then some bp.1 else none

def ovElems (ov : List (Nat × Nat × Nat)) (c : Nat) : List Nat :=
  ov.filterMap fun e => if e.2.2 = c then some (ovMask e) else none

def pairIndices (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i, j)

def modPairs (n : Nat) (blocks : List Nat) (ov : List (Nat × Nat × Nat)) (c : Nat) : List Nat :=
  (pairIndices n).filterMap fun ij =>
    let p := (1 <<< ij.1) ||| (1 <<< ij.2)
    if fits blocks p && decide (ovLookupMask ov p = none) && decide ((ij.1 + ij.2) % n = c) then
      some p
    else none

def groupMod (n : Nat) (blocks : List Nat) (packed : Nat) (ov : List (Nat × Nat × Nat)) (c : Nat) : List Nat :=
  largeElems blocks packed c ++ ovElems ov c ++ modPairs n blocks ov c

def groupsMod (n : Nat) (blocks : List Nat) (packed : Nat) (ov : List (Nat × Nat × Nat)) : List (List Nat) :=
  (List.range n).map (groupMod n blocks packed ov)

def allPairsBool {α : Type} [DecidableEq α] (xs : List α) (p : α → α → Bool) : Bool :=
  xs.all fun x => xs.all fun y => p x y

def largeCert (blocks : List Nat) (packed : Nat) : Bool :=
  allPairsBool blocks.zipIdx fun bp bq =>
    decide (bp.2 = bq.2) || ((bp.1 &&& bq.1) == 0) || (pos packed bp.2 != pos packed bq.2)

def largeColorsCert (n : Nat) (blocks : List Nat) (packed : Nat) : Bool :=
  blocks.zipIdx.all fun bp => decide (pos packed bp.2 < n)

def ovBasicCert (n : Nat) (blocks : List Nat) (ov : List (Nat × Nat × Nat)) : Bool :=
  ov.all fun e =>
    decide (e.1 < e.2.1) && decide (e.2.1 < n) && decide (e.2.2 < n) &&
      fits blocks (ovMask e)

def ovLargeCert (blocks : List Nat) (packed : Nat) (ov : List (Nat × Nat × Nat)) : Bool :=
  ov.all fun e =>
    blocks.zipIdx.all fun bp =>
      if bp.1.testBit e.1 || bp.1.testBit e.2.1 then
        pos packed bp.2 != e.2.2
      else true

def ovPairCert (ov : List (Nat × Nat × Nat)) : Bool :=
  allPairsBool ov fun e f =>
    if ovMask e = ovMask f then decide (e.2.2 = f.2.2)
    else ((ovMask e &&& ovMask f) == 0) || (e.2.2 != f.2.2)

def noLargeModCert (n : Nat) (blocks : List Nat) (packed : Nat) (ov : List (Nat × Nat × Nat)) : Bool :=
  blocks.zipIdx.all fun bp =>
    (List.range n).all fun x =>
      let c := pos packed bp.2
      let z := (c + n - x) % n
      let p := (1 <<< x) ||| (1 <<< z)
      !(bp.1.testBit x) ||
        decide (z = x) ||
        !(fits blocks p) ||
        decide (ovLookupMask ov p ≠ none)

def ovEndpointCert (n : Nat) (blocks : List Nat) (ov : List (Nat × Nat × Nat))
    (x y c : Nat) : Bool :=
  let z := (c + n - x) % n
  let p := (1 <<< x) ||| (1 <<< z)
  decide (z = x ∨ z = y) || !(fits blocks p) || decide (ovLookupMask ov p ≠ none)

def noOvModCert (n : Nat) (blocks : List Nat) (ov : List (Nat × Nat × Nat)) : Bool :=
  ov.all fun e =>
    ovEndpointCert n blocks ov e.1 e.2.1 e.2.2 &&
    ovEndpointCert n blocks ov e.2.1 e.1 e.2.2

def modCertOK (n : Nat) (blocks : List Nat) (packed : Nat) (ov : List (Nat × Nat × Nat)) : Bool :=
  largeColorsCert n blocks packed && largeCert blocks packed &&
    ovBasicCert n blocks ov && ovLargeCert blocks packed ov && ovPairCert ov &&
    noLargeModCert n blocks packed ov && noOvModCert n blocks ov


end E19Atomic

namespace E19AtomicMask

open E19Atomic

def applyPosGo (w b : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | i :: is, acc => applyPosGo w b is (if b.testBit i then acc ||| (1 <<< pos w i) else acc)

def applyMaskPos (n w b : Nat) : Nat := applyPosGo w b (List.range n) 0



def termRowOK (n w : Nat) (blocks : List Nat) (packed : Nat) : Bool :=
  permOK n w && blocks.all (· < 2 ^ n) &&
    (blocks.map (applyMaskPos n w)).all (· < 2 ^ n) &&
    modCertOK n (blocks.map (applyMaskPos n w)) packed []

end E19AtomicMask

namespace E19Sat

def costof (s : Nat) : Nat := if s = 3 then 2 else if s = 4 then 5 else 9

def popc (b : Nat) : Nat :=
  (b &&& 1) + ((b >>> 1) &&& 1) + ((b >>> 2) &&& 1) + ((b >>> 3) &&& 1) + ((b >>> 4) &&& 1) +
  ((b >>> 5) &&& 1) + ((b >>> 6) &&& 1) + ((b >>> 7) &&& 1) + ((b >>> 8) &&& 1) +
  ((b >>> 9) &&& 1) + ((b >>> 10) &&& 1) + ((b >>> 11) &&& 1) + ((b >>> 12) &&& 1)

end E19Sat

namespace E19E2E

def supBits (bs : List Nat) : Nat := bs.foldr (· ||| ·) 0

end E19E2E

namespace E19TerminalScan

open E19Sat E19E2E

inductive NTree where
  | leaf (x : Nat)
  | node (l r : NTree)

def lookupTree : Nat → NTree → Nat → Nat
  | 0, NTree.leaf x, _ => x
  | d+1, NTree.node l r, i => lookupTree d (if i.testBit d then r else l) i
  | _, _, _ => 0

def checkType1 (blocks : List Nat) (packed : Nat) (ov : List (Nat × Nat × Nat)) : Bool :=
  blocks.all (· < 8192) && E19Atomic.modCertOK 13 blocks packed ov

def terminalEntryValid (e : Nat) : Bool := decide ((e &&& 1) = 1)
def terminalEntryW (e : Nat) : Nat := (e >>> 1) &&& ((1 <<< 65) - 1)
def terminalEntryPacked (e : Nat) : Nat := (e >>> 66) &&& ((1 <<< 62) - 1)

def scanTerminalNodes (target : Nat) (core : List Nat)
    (extOfNode : Nat → List Nat) (candAt termEntryAt : Nat → Nat) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, limit, i =>
    if limit ≤ i then true else
    let t := extOfNode i
    let bs := core ++ t.map candAt
    let exact := decide (popc (supBits bs) = target)
    let e := termEntryAt i
    if exact then
      terminalEntryValid e && E19AtomicMask.termRowOK 13 (terminalEntryW e) bs (terminalEntryPacked e) &&
        scanTerminalNodes target core extOfNode candAt termEntryAt fuel limit (i+1)
    else
      decide (e = 0) && scanTerminalNodes target core extOfNode candAt termEntryAt fuel limit (i+1)


def terminalEntryType1 (e : Nat) : Bool := decide (((e >>> 127) &&& 1) = 1)
def terminalEntryT1Index (e : Nat) : Nat := (e >>> 1) &&& 8191

def terminalRowDenseOK (term1At : Nat → Nat × List (Nat × Nat × Nat))
    (e : Nat) (bs : List Nat) : Bool :=
  terminalEntryValid e &&
    if terminalEntryType1 e then
      let r := term1At (terminalEntryT1Index e)
      checkType1 bs r.1 r.2
    else
      E19AtomicMask.termRowOK 13 (terminalEntryW e) bs (terminalEntryPacked e)

def terminalNodeDenseOK (target : Nat) (core : List Nat)
    (extOfNode : Nat → List Nat) (candAt termEntryAt : Nat → Nat)
    (term1At : Nat → Nat × List (Nat × Nat × Nat)) (i : Nat) : Bool :=
  let t := extOfNode i
  let bs := core ++ t.map candAt
  let exact := decide (popc (supBits bs) = target)
  let e := termEntryAt i
  if exact then terminalRowDenseOK term1At e bs else decide (e = 0)

def scanTerminalListT1 (target : Nat) (core : List Nat)
    (extOfNode : Nat → List Nat) (candAt termEntryAt : Nat → Nat)
    (term1At : Nat → Nat × List (Nat × Nat × Nat)) (inds : List Nat) : Bool :=
  inds.all (terminalNodeDenseOK target core extOfNode candAt termEntryAt term1At)

def scanTerminalNodesT1 (target : Nat) (core : List Nat)
    (extOfNode : Nat → List Nat) (candAt termEntryAt : Nat → Nat)
    (term1At : Nat → Nat × List (Nat × Nat × Nat)) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, limit, i =>
    if limit ≤ i then true else
    let t := extOfNode i
    let bs := core ++ t.map candAt
    let exact := decide (popc (supBits bs) = target)
    let e := termEntryAt i
    if exact then
      terminalRowDenseOK term1At e bs &&
        scanTerminalNodesT1 target core extOfNode candAt termEntryAt term1At fuel limit (i+1)
    else
      decide (e = 0) && scanTerminalNodesT1 target core extOfNode candAt termEntryAt term1At fuel limit (i+1)


end E19TerminalScan

namespace E19Sat

open E19Atomic E19AtomicMask

def blocksOf (core candL t : List Nat) : List Nat := core ++ t.map (fun a => candL.getD a 0)

def costL (bs : List Nat) : Nat := (bs.map (fun b => costof (popc b))).sum

def legalBits (bs : List Nat) (b : Nat) : Bool :=
  decide (b < 8192) && decide (3 ≤ popc b) && decide (popc b ≤ 5) &&
    bs.all (fun u => clear (b &&& u) == 0) && decide (costL bs + costof (popc b) ≤ 23)

def wfBlocks (bs : List Nat) : Bool := bs.all (· < 8192) && decide bs.Nodup

def setEqL (xs ys : List Nat) : Bool := xs.all (ys.contains ·) && ys.all (xs.contains ·)

def setBits : List Nat → Nat
  | [] => 0
  | b :: bs => setBits bs ||| (1 <<< b)

def setEqB (xs ys : List Nat) : Bool := xs.all (ys.contains ·) && ys.all (xs.contains ·)

def quickLegal (ext : List Nat) (cst : Nat) (bc : Nat × Nat) : Bool :=
  ext.all (fun u => clear (bc.1 &&& u) == 0) && decide (cst + bc.2 ≤ 23)

def attemptOK (core candL perms : List Nat) (mem : List Nat → Bool) (bs : List Nat) (b : Nat)
    (wt : Nat × List Nat) : Bool :=
  decide (wt.1 < perms.length) && mem wt.2 &&
    setEqB ((b :: bs).map (applyMaskPos 13 (perms.getD wt.1 0))) (blocksOf core candL wt.2)

def checkNode (core candL perms : List Nat) (mem : List Nat → Bool) (bs ext : List Nat) (cst : Nat) :
    List (Nat × Nat) → List (Nat × List Nat) → Bool
  | [], _ => true
  | bc :: cs, ws =>
    if quickLegal ext cst bc then
      match ws with
      | w :: ws' => attemptOK core candL perms mem bs bc.1 w &&
          checkNode core candL perms mem bs ext cst cs ws'
      | [] => false
    else checkNode core candL perms mem bs ext cst cs ws

def candList (core : List Nat) : List Nat := (List.range 8192).filter (legalBits core)

def candCost (candL : List Nat) : List (Nat × Nat) := candL.map fun b => (b, costof (popc b))

def satOK (core candL : List Nat) (candC : List (Nat × Nat)) (perms : List Nat) (mem : List Nat → Bool)
    (nodes : List (List Nat × List (Nat × List Nat))) : Bool :=
  nodes.all fun nw =>
    wfBlocks (blocksOf core candL nw.1) &&
      checkNode core candL perms mem (blocksOf core candL nw.1) (nw.1.map (fun a => candL.getD a 0))
        (costL (blocksOf core candL nw.1)) candC nw.2


end E19Sat

namespace E19SatTarget

open E19Sat E19E2E

def quickViable (target : Nat) (bs : List Nat) (cst : Nat) (bc : Nat × Nat) : Bool :=
  let sup := supBits bs ||| bc.1
  let cc := cst + bc.2
  decide (popc sup ≤ target) && decide (target ≤ popc sup + 3 * ((23 - cc) / 2))

def checkNodeTarget (target : Nat) (core candL perms : List Nat) (mem : List Nat → Bool)
    (bs ext : List Nat) (cst : Nat) :
    List (Nat × Nat) → List (Nat × List Nat) → Bool
  | [], _ => true
  | bc :: cs, ws =>
    if quickLegal ext cst bc then
      if quickViable target bs cst bc then
        match ws with
        | w :: ws' => attemptOK core candL perms mem bs bc.1 w &&
            checkNodeTarget target core candL perms mem bs ext cst cs ws'
        | [] => false
      else checkNodeTarget target core candL perms mem bs ext cst cs ws
    else checkNodeTarget target core candL perms mem bs ext cst cs ws

def satOKTarget (target : Nat) (core candL : List Nat) (candC : List (Nat × Nat)) (perms : List Nat)
    (mem : List Nat → Bool) (nodes : List (List Nat × List (Nat × List Nat))) : Bool :=
  nodes.all fun nw =>
    wfBlocks (blocksOf core candL nw.1) &&
      checkNodeTarget target core candL perms mem (blocksOf core candL nw.1)
        (nw.1.map (fun a => candL.getD a 0)) (costL (blocksOf core candL nw.1)) candC nw.2


end E19SatTarget

namespace E19FastSatTarget

open E19AtomicMask E19Sat E19E2E E19SatTarget

def bits (x pos len : Nat) : Nat := (x >>> pos) &&& ((1 <<< len) - 1)
def permFastAt (permChunks : List (List Nat)) (i : Nat) : Nat :=
  (permChunks.getD (i/16) []).getD (i%16) 0

def attemptOKFast (core candL : List Nat) (permCount : Nat) (permChunks : List (List Nat)) (mem : List Nat → Bool)
    (bs : List Nat) (b : Nat) (wt : Nat × List Nat) : Bool :=
  decide (wt.1 < permCount) && mem wt.2 &&
    setEqB ((b :: bs).map (applyMaskPos 13 (permFastAt permChunks wt.1))) (blocksOf core candL wt.2)

def checkNodeTargetFast (target : Nat) (core candL : List Nat) (permCount : Nat) (permChunks : List (List Nat))
    (mem : List Nat → Bool) (bs ext : List Nat) (cst : Nat) :
    List (Nat × Nat) → List (Nat × List Nat) → Bool
  | [], _ => true
  | bc :: cs, ws =>
    if quickLegal ext cst bc then
      if quickViable target bs cst bc then
        match ws with
        | w :: ws' => attemptOKFast core candL permCount permChunks mem bs bc.1 w &&
          checkNodeTargetFast target core candL permCount permChunks mem bs ext cst cs ws'
        | [] => false
      else checkNodeTargetFast target core candL permCount permChunks mem bs ext cst cs ws
    else checkNodeTargetFast target core candL permCount permChunks mem bs ext cst cs ws

def satOKTargetFast (target : Nat) (core candL : List Nat) (candC : List (Nat × Nat))
    (permCount : Nat) (permChunks : List (List Nat)) (mem : List Nat → Bool)
    (nodes : List (List Nat × List (Nat × List Nat))) : Bool :=
  nodes.all fun nw =>
    wfBlocks (blocksOf core candL nw.1) &&
      checkNodeTargetFast target core candL permCount permChunks mem (blocksOf core candL nw.1)
        (nw.1.map (fun a => candL.getD a 0)) (costL (blocksOf core candL nw.1)) candC nw.2

end E19FastSatTarget

-- module E19m.Mod

open Finset

namespace E19Atomic

variable {α : Type*} [Fintype α] [DecidableEq α]

def incType : List (Finset α) → α → ℕ
  | [], _ => 0
  | B :: bs, x => (if x ∈ B then 1 else 0) + 2 * incType bs x

theorem incType_eq_head_tail {B : Finset α} {bs : List (Finset α)} {x y : α}
    (h : incType (B :: bs) x = incType (B :: bs) y) :
    (x ∈ B ↔ y ∈ B) ∧ incType bs x = incType bs y := by
  unfold incType at h
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx, hy] at h
  · exact ⟨iff_of_true hx hy, h⟩
  · omega
  · omega
  · exact ⟨iff_of_false hx hy, h⟩

theorem mem_iff_of_incType_eq {bs : List (Finset α)} {x y : α}
    (h : incType bs x = incType bs y) {B : Finset α} (hB : B ∈ bs) :
    x ∈ B ↔ y ∈ B := by
  induction bs with
  | nil => simp at hB
  | cons C cs ih =>
    rcases List.mem_cons.mp hB with rfl | htail
    · exact (incType_eq_head_tail h).1
    · exact ih (incType_eq_head_tail h).2 htail

theorem incType_symm_of_preserving {bs : List (Finset α)} {σ : Equiv.Perm α}
    (hσ : ∀ x, incType bs (σ x) = incType bs x) (y : α) :
    incType bs (σ.symm y) = incType bs y := by
  have h := hσ (σ.symm y)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem map_eq_of_incType_preserving {bs : List (Finset α)} {σ : Equiv.Perm α}
    (hσ : ∀ x, incType bs (σ x) = incType bs x) {B : Finset α} (hB : B ∈ bs) :
    B.map σ.toEmbedding = B := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact (mem_iff_of_incType_eq (hσ x) hB).mpr hx
  · intro hy
    refine Finset.mem_map.mpr ⟨σ.symm y, ?_, ?_⟩
    · exact (mem_iff_of_incType_eq (incType_symm_of_preserving hσ y) hB).mpr hy
    · simp

theorem exists_mem_of_incType_ne_zero {bs : List (Finset α)} {x : α}
    (h : incType bs x ≠ 0) : ∃ B ∈ bs, x ∈ B := by
  induction bs with
  | nil => simp [incType] at h
  | cons C cs ih =>
    unfold incType at h
    by_cases hx : x ∈ C
    · exact ⟨C, by simp, hx⟩
    · simp [hx] at h
      obtain ⟨B,hB,hxB⟩ := ih h
      exact ⟨B, List.mem_cons_of_mem C hB, hxB⟩

theorem eq_of_same_nonzero_incType {bs : List (Finset α)} {c : Finset α}
    (hlinear : ∀ B ∈ bs, (B ∩ c).card ≤ 1)
    {x y : α} (hx : x ∈ c) (hy : y ∈ c)
    (htype : incType bs x = incType bs y) (hne : incType bs x ≠ 0) :
    x = y := by
  obtain ⟨B,hB,hxB⟩ := exists_mem_of_incType_ne_zero hne
  have hyB : y ∈ B := (mem_iff_of_incType_eq htype hB).mp hxB
  exact Finset.card_le_one.mp (hlinear B hB) x (mem_inter.mpr ⟨hxB,hx⟩) y (mem_inter.mpr ⟨hyB,hy⟩)

theorem incType_testBit (bs : List (Finset α)) (x : α) (i : ℕ) :
    (incType bs x).testBit i = true ↔
      ∃ B ∈ bs[i]?, x ∈ B := by
  induction bs generalizing i with
  | nil =>
    cases i <;> simp [incType]
  | cons C cs ih =>
    cases i with
    | zero =>
      unfold incType
      by_cases hx : x ∈ C <;> simp [hx, Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_succ]
      rw [show incType (C :: cs) x = (if x ∈ C then 1 else 0) + 2 * incType cs x from rfl]
      have hdiv : ((if x ∈ C then 1 else 0) + 2 * incType cs x) / 2 = incType cs x := by
        by_cases hx : x ∈ C <;> simp [hx] <;> omega
      rw [hdiv]
      simpa [List.getElem?_cons_succ] using ih j

theorem exists_testBit_of_ne_zero {m : ℕ} (hm : m ≠ 0) : ∃ i, m.testBit i = true := by
  cases hb : m.bitIndices with
  | nil =>
    have hsum := Nat.sum_map_two_pow_bitIndices m
    rw [hb] at hsum
    simp at hsum
    omega
  | cons i is =>
    refine ⟨i, ?_⟩
    exact Nat.mem_bitIndices.mp (by simp [hb])

theorem disjoint_incType_of_linearity {bs : List (Finset α)} {c : Finset α}
    (hlinear : ∀ B ∈ bs, (B ∩ c).card ≤ 1)
    {x y : α} (hx : x ∈ c) (hy : y ∈ c) (hxy : x ≠ y) :
    (incType bs x) &&& (incType bs y) = 0 := by
  by_contra hne
  obtain ⟨i,hi⟩ := exists_testBit_of_ne_zero hne
  rw [Nat.testBit_and] at hi
  simp at hi
  obtain ⟨hxbit,hybit⟩ := hi
  obtain ⟨B,hB,hxB⟩ := (incType_testBit bs x i).mp hxbit
  obtain ⟨C,hC,hyC⟩ := (incType_testBit bs y i).mp hybit
  have hBC : B = C := by
    exact Option.some.inj (hB.symm.trans hC)
  subst C
  have hBl : B ∈ bs := List.mem_of_getElem? hB
  have hcard := hlinear B hBl
  have xmem : x ∈ B ∩ c := Finset.mem_inter.mpr ⟨hxB,hx⟩
  have ymem : y ∈ B ∩ c := Finset.mem_inter.mpr ⟨hyC,hy⟩
  exact hxy (Finset.card_le_one.mp hcard x xmem y ymem)


def fiberIn (ty : α → ℕ) (q : ℕ) (s : Finset α) : Finset {x : α // ty x = q} :=
  univ.filter (fun x => (x : α) ∈ s)

theorem fiberIn_card (ty : α → ℕ) (q : ℕ) (s : Finset α) :
    (fiberIn ty q s).card = (s.filter fun x => ty x = q).card := by
  classical
  have himage : (fiberIn ty q s).image (fun x : {x : α // ty x = q} => (x : α)) =
      s.filter (fun x => ty x = q) := by
    ext x
    simp [fiberIn]
  rw [← himage]
  exact (Finset.card_image_of_injective (fiberIn ty q s) Subtype.val_injective).symm

theorem fiber_perm_map (ty : α → ℕ) (s t : Finset α)
    (hcard : s.card = t.card)
    (h : ∀ q, (fiberIn ty q s).card = (fiberIn ty q t).card) :
    ∃ σ : Equiv.Perm α, s.map σ.toEmbedding = t ∧ (∀ x, ty (σ x) = ty x) := by
  classical
  choose τ hτ using fun q => Equiv.Perm.exists_map_finset_eq (fiberIn ty q s) (fiberIn ty q t) (h q)
  let σ := Equiv.ofFiberEquiv (f := ty) (g := ty) (fun q => τ q)
  have hval (x : α) : σ x = ((τ (ty x)) ⟨x, rfl⟩ : α) := by
    rw [show σ x = ((τ (ty x)) ((Equiv.sigmaFiberEquiv ty).symm x).snd : α) from
      Equiv.ofFiberEquiv_apply (fun q => τ q) x]
    congr 1
  have hsub : s.map σ.toEmbedding ⊆ t := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    have xmem : (⟨x,rfl⟩ : {z : α // ty z = ty x}) ∈ fiberIn ty (ty x) s := by
      simp [fiberIn,hx]
    have xmem2 : ((τ (ty x)) ⟨x,rfl⟩) ∈ fiberIn ty (ty x) t := by
      rw [← hτ (ty x)]
      exact Finset.mem_map.mpr ⟨⟨x,rfl⟩,xmem,rfl⟩
    have htmem : ((τ (ty x)) ⟨x,rfl⟩ : α) ∈ t := by
      simpa [fiberIn] using xmem2
    show σ x ∈ t
    rw [hval x]
    exact htmem
  refine ⟨σ, ?_, ?_⟩
  · exact Finset.eq_of_subset_of_card_le hsub (by simpa [Finset.card_map] using hcard.ge)
  · intro x
    exact Equiv.ofFiberEquiv_map (fun q => τ q) x

theorem card_eq_zero_add_hittypes (ty : α → ℕ) (c : Finset α)
    (h1 : ∀ q, q ≠ 0 → (c.filter fun x => ty x = q).card ≤ 1) :
    c.card = (c.filter fun x => ty x = 0).card + ((c.image ty).erase 0).card := by
  classical
  let f := fun q => (c.filter fun x => ty x = q).card
  have hsum : c.card = ∑ q ∈ c.image ty, f q := Finset.card_eq_sum_card_image ty c
  have hsplit : (∑ q ∈ c.image ty, f q) = f 0 + ∑ q ∈ (c.image ty).erase 0, f q := by
    by_cases hz : 0 ∈ c.image ty
    · exact (Finset.add_sum_erase (c.image ty) f hz).symm
    · have he : (c.image ty).erase 0 = c.image ty := Finset.erase_eq_of_notMem hz
      have hz0 : f 0 = 0 := by
        rw [Finset.card_eq_zero]
        rw [Finset.filter_eq_empty_iff]
        intro x hx
        by_contra hty
        apply hz
        exact Finset.mem_image.mpr ⟨x,hx,hty⟩
      rw [he,hz0,zero_add]
  have hone : ∀ q ∈ (c.image ty).erase 0, f q = 1 := by
    intro q hq
    have hqimg : q ∈ c.image ty := Finset.mem_of_mem_erase hq
    have hq0 : q ≠ 0 := Finset.ne_of_mem_erase hq
    obtain ⟨x,hx,hty⟩ := Finset.mem_image.mp hqimg
    have hxq : x ∈ c.filter (fun z => ty z = q) := Finset.mem_filter.mpr ⟨hx,hty⟩
    have pos : 0 < f q := Finset.card_pos.mpr ⟨x,hxq⟩
    have le := h1 q hq0
    exact Nat.le_antisymm le (Nat.succ_le_of_lt pos)
  calc
    c.card = ∑ q ∈ c.image ty, f q := hsum
    _ = f 0 + ∑ q ∈ (c.image ty).erase 0, f q := hsplit
    _ = f 0 + ∑ q ∈ (c.image ty).erase 0, 1 := by
      congr 1
      exact Finset.sum_congr rfl hone
    _ = f 0 + ((c.image ty).erase 0).card := by
      simp

theorem canonicalize_candidate {bs : List (Finset α)} {c canonical : Finset α}
    (hcard : c.card = canonical.card)
    (hfiber : ∀ q, ((c.filter fun x => incType bs x = q).card) =
      ((canonical.filter fun x => incType bs x = q).card)) :
    ∃ σ : Equiv.Perm α, c.map σ.toEmbedding = canonical ∧
      ∀ B ∈ bs, B.map σ.toEmbedding = B := by
  classical
  have hf : ∀ q, (fiberIn (incType bs) q c).card = (fiberIn (incType bs) q canonical).card := by
    intro q
    rw [fiberIn_card,fiberIn_card]
    exact hfiber q
  obtain ⟨σ,hmap,hty⟩ := fiber_perm_map (incType bs) c canonical hcard hf
  exact ⟨σ,hmap,fun B hB => map_eq_of_incType_preserving hty hB⟩

end E19Atomic


namespace E19AtomicMask

open Finset E19Atomic

def encode {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode (n mask : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => mask.testBit i.val)

def count (mask : ℕ) : ℕ := mask.bitIndices.length

theorem testBit_encode_nat {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha,
      Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    simp

theorem testBit_encode {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (encode A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode_nat]
  exact ⟨fun ⟨j,hj,e⟩ => (Fin.ext e : j = i) ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

theorem encode_lt {n : ℕ} (A : Finset (Fin n)) : encode A < 2^n := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2^a.val ||| encode A from fold_insert ha]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a.isLt) ih

theorem decode_encode {n : ℕ} (A : Finset (Fin n)) : decode n (encode A) = A := by
  ext i
  simp [decode,testBit_encode]

theorem encode_decode {n mask : ℕ} (lt : mask < 2^n) : encode (decode n mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [testBit_encode_nat]
  by_cases hj : j < n
  · constructor
    · rintro ⟨i,hi,rfl⟩
      exact (mem_filter.mp hi).2
    · intro hb
      exact ⟨⟨j,hj⟩,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ j)))
    rw [h]
    simp only [Bool.false_eq_true,iff_false,not_exists]
    rintro i ⟨hi,he⟩
    have := i.isLt
    omega

theorem encode_inter {n : ℕ} (A B : Finset (Fin n)) :
    encode (A ∩ B) = encode A &&& encode B := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,testBit_encode_nat,testBit_encode_nat,testBit_encode_nat]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨⟨i,(mem_inter.mp hi).1,e⟩,⟨i,(mem_inter.mp hi).2,e⟩⟩
  · rintro ⟨⟨i,hi,e⟩,⟨k,hk,f⟩⟩
    have eq : i = k := Fin.ext (e.trans f.symm)
    exact ⟨i,mem_inter.mpr ⟨hi,eq ▸ hk⟩,e⟩

theorem count_encode {n : ℕ} (A : Finset (Fin n)) : count (encode A) = A.card := by
  have eq : (encode A).bitIndices.toFinset = A.image Fin.val := by
    ext j
    simp only [List.mem_toFinset,Nat.mem_bitIndices,testBit_encode_nat,mem_image]
  have h := congrArg Finset.card eq
  simpa only [count,List.card_toFinset,List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

def typeMask : List ℕ → ℕ → ℕ
  | [], _ => 0
  | b :: bs, v => (if b.testBit v then 1 else 0) + 2 * typeMask bs v

def selMask (n b : ℕ) (bit : Bool) : ℕ :=
  if bit then b else (((1 <<< n) - 1) ^^^ b)

def atomMask : ℕ → List ℕ → ℕ → ℕ
  | n, [], q => if q = 0 then (1 <<< n) - 1 else 0
  | n, b :: bs, q => selMask n b (q.testBit 0) &&& atomMask n bs (q / 2)

theorem incType_eq_typeMask {n : ℕ} (blocks : List ℕ) (x : Fin n) :
    incType (blocks.map (decode n)) x = typeMask blocks x.val := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    unfold incType typeMask
    have hx : x ∈ decode n b ↔ b.testBit x.val = true := by
      simp [decode]
    by_cases hb : b.testBit x.val = true
    · have hxm : x ∈ decode n b := hx.mpr hb
      simp [hxm,hb,ih]
    · have hxm : x ∉ decode n b := by
        intro h
        exact hb (hx.mp h)
      simp [hxm,hb,ih]


theorem testBit_selMask {n b v : ℕ} (bit : Bool) (hv : v < n) :
    (selMask n b bit).testBit v = (if bit then b.testBit v else !(b.testBit v)) := by
  unfold selMask
  cases bit
  · simp only [Bool.false_eq_true, if_false]
    rw [Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    simp [hv]
  · simp

theorem testBit_atomMask {n v : ℕ} (blocks : List ℕ) (q : ℕ) (hv : v < n) :
    (atomMask n blocks q).testBit v = true ↔ typeMask blocks v = q := by
  induction blocks generalizing q with
  | nil =>
    unfold atomMask typeMask
    by_cases hq : q = 0
    · subst q
      simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, hv]
    · rw [if_neg hq]
      simp
      exact fun h : 0 = q => hq h.symm
  | cons b bs ih =>
    unfold atomMask typeMask
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_selMask _ hv, ih (q / 2)]
    constructor
    · rintro ⟨hhead,htail⟩
      have hm : (if b.testBit v then 1 else 0) = q % 2 := by
        rw [Nat.testBit_zero] at hhead
        rcases Nat.mod_two_eq_zero_or_one q with hqmod | hqmod <;>
          cases hbv : b.testBit v <;> simp [hbv,hqmod] at hhead ⊢
      omega
    · intro hqeq
      have hzero : (if b.testBit v then 1 else 0) < 2 := by
        cases b.testBit v <;> simp
      have hparts : typeMask bs v = q / 2 ∧ (if b.testBit v then 1 else 0) = q % 2 := by
        omega
      constructor
      · have hm := hparts.2
        rw [Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one q with hqmod | hqmod <;>
          cases hbv : b.testBit v <;> simp [hbv,hqmod] at hm ⊢
      · exact hparts.1


theorem fullMask_lt (n : ℕ) : (1 <<< n) - 1 < 2 ^ n := by
  rw [Nat.shiftLeft_eq, one_mul]
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

theorem selMask_lt {n b : ℕ} (bit : Bool) (hb : b < 2 ^ n) : selMask n b bit < 2 ^ n := by
  unfold selMask
  cases bit
  · simp
    exact Nat.xor_lt_two_pow (fullMask_lt n) hb
  · simpa using hb

theorem atomMask_lt {n : ℕ} (blocks : List ℕ) (q : ℕ)
    (hb : ∀ b ∈ blocks, b < 2 ^ n) : atomMask n blocks q < 2 ^ n := by
  induction blocks generalizing q with
  | nil =>
    unfold atomMask
    by_cases hq : q = 0
    · subst q
      rw [if_pos rfl]
      exact fullMask_lt n
    · rw [if_neg hq]
      exact Nat.two_pow_pos n
  | cons b bs ih =>
    unfold atomMask
    exact Nat.and_lt_two_pow _ (ih (q / 2) fun x hx => hb x (List.mem_cons_of_mem b hx))

theorem decode_atomMask {n : ℕ} (blocks : List ℕ) (q : ℕ)
    (hb : ∀ b ∈ blocks, b < 2 ^ n) (x : Fin n) :
    x ∈ decode n (atomMask n blocks q) ↔ incType (blocks.map (decode n)) x = q := by
  have hmem : x ∈ decode n (atomMask n blocks q) ↔
      (atomMask n blocks q).testBit x.val = true := by
    simp [decode]
  rw [hmem, testBit_atomMask blocks q x.isLt, incType_eq_typeMask]

theorem count_typeIn {n : ℕ} (C : Finset (Fin n)) (blocks : List ℕ) (q : ℕ)
    (hb : ∀ b ∈ blocks, b < 2 ^ n) :
    count (encode C &&& atomMask n blocks q) =
      (C.filter fun x => incType (blocks.map (decode n)) x = q).card := by
  have hde : encode (decode n (atomMask n blocks q)) = atomMask n blocks q :=
    encode_decode (atomMask_lt blocks q hb)
  rw [← hde, ← encode_inter, count_encode]
  congr 1
  ext x
  simp [decode_atomMask blocks q hb x]


def hitScan (blocks : List ℕ) (c : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | v :: vs, acc =>
    hitScan blocks c vs
      (if c.testBit v && typeMask blocks v != 0 then acc ||| (1 <<< typeMask blocks v) else acc)

theorem testBit_hitScan (blocks : List ℕ) (c : ℕ) (q : ℕ) :
    ∀ (vs : List ℕ) (acc : ℕ),
      (hitScan blocks c vs acc).testBit q = true ↔
        acc.testBit q = true ∨
          ∃ v ∈ vs, c.testBit v = true ∧ typeMask blocks v = q ∧ q ≠ 0 := by
  intro vs
  induction vs with
  | nil =>
    intro acc
    simp [hitScan]
  | cons v vs ih =>
    intro acc
    unfold hitScan
    by_cases hv : c.testBit v && typeMask blocks v != 0
    · rw [if_pos hv]
      rw [ih (acc ||| (1 <<< typeMask blocks v))]
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        decide_eq_true_eq]
      constructor
      · rintro ((hacc | hqeq) | ⟨w,hw,hwc,hwt,hq0⟩)
        · exact Or.inl hacc
        · subst hqeq
          right
          refine ⟨v, List.mem_cons_self, ?_, rfl, ?_⟩
          · have hcv : c.testBit v = true := (Bool.and_eq_true_iff.mp hv).1
            exact hcv
          · have htne : typeMask blocks v ≠ 0 := bne_iff_ne.mp (Bool.and_eq_true_iff.mp hv).2
            exact htne
        · exact Or.inr ⟨w, List.mem_cons_of_mem v hw, hwc, hwt, hq0⟩
      · rintro (hacc | ⟨w,hw,hwc,hwt,hq0⟩)
        · exact Or.inl (Or.inl hacc)
        · rcases List.mem_cons.mp hw with rfl | hwtail
          · subst hwt
            exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨w,hwtail,hwc,hwt,hq0⟩
    · rw [if_neg hv]
      rw [ih acc]
      constructor
      · rintro (hacc | ⟨w,hw,rest⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨w, List.mem_cons_of_mem v hw, rest⟩
      · rintro (hacc | ⟨w,hw,hwc,hwt,hq0⟩)
        · exact Or.inl hacc
        · rcases List.mem_cons.mp hw with rfl | hwtail
          · subst hwt
            exfalso
            apply hv
            exact Bool.and_eq_true_iff.mpr ⟨hwc, bne_iff_ne.mpr hq0⟩
          · exact Or.inr ⟨w,hwtail,hwc,hwt,hq0⟩

def hitMask (n : ℕ) (blocks : List ℕ) (c : ℕ) : ℕ := hitScan blocks c (List.range n) 0


theorem testBit_hitMask {n q : ℕ} (blocks : List ℕ) (c : ℕ) :
    (hitMask n blocks c).testBit q = true ↔
      q ≠ 0 ∧ ∃ v < n, c.testBit v = true ∧ typeMask blocks v = q := by
  unfold hitMask
  rw [testBit_hitScan]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range]
  constructor
  · rintro ⟨v,hv,hc,ht,hq⟩
    exact ⟨hq,v,hv,hc,ht⟩
  · rintro ⟨hq,v,hv,hc,ht⟩
    exact ⟨v,hv,hc,ht,hq⟩

theorem testBit_hitMask_encode {n q : ℕ} (blocks : List ℕ) (C : Finset (Fin n)) :
    (hitMask n blocks (encode C)).testBit q = true ↔
      q ≠ 0 ∧ ∃ x ∈ C, incType (blocks.map (decode n)) x = q := by
  rw [testBit_hitMask]
  constructor
  · rintro ⟨hq,v,hv,hc,ht⟩
    rw [testBit_encode_nat] at hc
    obtain ⟨x,hxC,hvx⟩ := hc
    refine ⟨hq,x,hxC,?_⟩
    rw [incType_eq_typeMask]
    rwa [hvx]
  · rintro ⟨hq,x,hxC,ht⟩
    refine ⟨hq,x.val,x.isLt,?_, ?_⟩
    · rw [testBit_encode_nat]
      exact ⟨x,hxC,rfl⟩
    · rw [← incType_eq_typeMask blocks x]
      exact ht


theorem filter_card_le_one_of_linear {n : ℕ} (blocks : List ℕ) (C : Finset (Fin n))
    (hlinear : ∀ B ∈ blocks.map (decode n), (B ∩ C).card ≤ 1)
    {q : ℕ} (hq : q ≠ 0) :
    (C.filter fun x => incType (blocks.map (decode n)) x = q).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [mem_filter] at hx hy
  have hne : incType (blocks.map (decode n)) x ≠ 0 := by
    rw [hx.2]
    exact hq
  exact eq_of_same_nonzero_incType hlinear hx.1 hy.1 (hx.2.trans hy.2.symm) hne

theorem filter_card_eq_hit_indicator {n : ℕ} (blocks : List ℕ) (C : Finset (Fin n))
    (hlinear : ∀ B ∈ blocks.map (decode n), (B ∩ C).card ≤ 1) (q : ℕ) :
    (C.filter fun x => incType (blocks.map (decode n)) x = q).card =
      if q = 0 then (C.filter fun x => incType (blocks.map (decode n)) x = 0).card
      else if (hitMask n blocks (encode C)).testBit q then 1 else 0 := by
  classical
  by_cases hq : q = 0
  · subst q
    rfl
  · simp only [hq, if_false]
    by_cases hh : (hitMask n blocks (encode C)).testBit q = true
    · rw [hh]
      obtain ⟨_,x,hxC,ht⟩ := (testBit_hitMask_encode blocks C).mp hh
      have hxmem : x ∈ C.filter (fun z => incType (blocks.map (decode n)) z = q) :=
        mem_filter.mpr ⟨hxC,ht⟩
      have pos : 0 < (C.filter fun z => incType (blocks.map (decode n)) z = q).card :=
        Finset.card_pos.mpr ⟨x,hxmem⟩
      have le := filter_card_le_one_of_linear blocks C hlinear hq
      exact Nat.le_antisymm le (Nat.succ_le_of_lt pos)
    · have hbfalse : (hitMask n blocks (encode C)).testBit q = false :=
        Bool.eq_false_iff.mpr hh
      rw [hbfalse]
      have hempty : C.filter (fun x => incType (blocks.map (decode n)) x = q) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hxC htq
        have hit : (hitMask n blocks (encode C)).testBit q = true := by
          rw [testBit_hitMask_encode]
          exact ⟨hq,x,hxC,htq⟩
        rw [hbfalse] at hit
        contradiction
      simp [hempty]


theorem count_hitMask {n : ℕ} (blocks : List ℕ) (C : Finset (Fin n)) :
    count (hitMask n blocks (encode C)) =
      ((C.image fun x => incType (blocks.map (decode n)) x).erase 0).card := by
  have eq : (hitMask n blocks (encode C)).bitIndices.toFinset =
      (C.image fun x => incType (blocks.map (decode n)) x).erase 0 := by
    ext q
    simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_erase, mem_image]
    rw [testBit_hitMask_encode]
  have h := congrArg Finset.card eq
  simpa only [count, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup] using h


def expectedTypeCount (hitMask z q : ℕ) : ℕ :=
  if q = 0 then z else if hitMask.testBit q then 1 else 0

def canonicalSpec (n : ℕ) (blocks : List ℕ) (hitMask z cmask : ℕ) : Bool :=
  (cmask < (1 <<< n)) &&
  count cmask == count hitMask + z &&
  (List.range (1 <<< blocks.length)).all fun q =>
    count (cmask &&& atomMask n blocks q) == expectedTypeCount hitMask z q

theorem canonicalSpec_sound {n : ℕ} {blocks : List ℕ} {hitMask z cmask : ℕ}
    (hblocks : ∀ b ∈ blocks, b < 2 ^ n)
    (h : canonicalSpec n blocks hitMask z cmask = true) :
    cmask < 2 ^ n ∧
      (decode n cmask).card = count hitMask + z ∧
      (∀ q < 1 <<< blocks.length,
        ((decode n cmask).filter fun x => incType (blocks.map (decode n)) x = q).card =
          expectedTypeCount hitMask z q) := by
  unfold canonicalSpec at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hbnd,hcard⟩,hall⟩ := h
  have hbnd' : cmask < 2 ^ n := by
    have hb := of_decide_eq_true hbnd
    rwa [Nat.shiftLeft_eq, one_mul] at hb
  refine ⟨hbnd', ?_, ?_⟩
  · have hc := beq_iff_eq.mp hcard
    have hde : encode (decode n cmask) = cmask := encode_decode hbnd'
    calc
      (decode n cmask).card = count cmask := by
        have hcount := count_encode (decode n cmask)
        rw [hde] at hcount
        exact hcount.symm
      _ = count hitMask + z := hc
  · intro q hq
    have hqmem : q ∈ List.range (1 <<< blocks.length) := List.mem_range.mpr hq
    have hqcheck := List.all_eq_true.mp hall q hqmem
    have hqeq := beq_iff_eq.mp hqcheck
    have hde : encode (decode n cmask) = cmask := encode_decode hbnd'
    have hcnt := count_typeIn (decode n cmask) blocks q hblocks
    rw [hde] at hcnt
    rw [← hcnt]
    exact hqeq


theorem typeMask_lt (blocks : List ℕ) (v : ℕ) : typeMask blocks v < 2 ^ blocks.length := by
  induction blocks with
  | nil =>
    simp [typeMask]
  | cons b bs ih =>
    unfold typeMask
    rw [List.length_cons, pow_succ]
    by_cases hb : b.testBit v <;> simp [hb] <;> omega

theorem incType_lt {n : ℕ} (blocks : List ℕ) (x : Fin n) :
    incType (blocks.map (decode n)) x < 2 ^ blocks.length := by
  rw [incType_eq_typeMask]
  exact typeMask_lt blocks x.val

theorem filter_card_zero_of_type_ge {n : ℕ} (blocks : List ℕ) (C : Finset (Fin n))
    {q : ℕ} (hq : 1 <<< blocks.length ≤ q) :
    (C.filter fun x => incType (blocks.map (decode n)) x = q).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hxC ht
  have lt := incType_lt blocks x
  rw [ht] at lt
  rw [Nat.shiftLeft_eq, one_mul] at hq
  omega

theorem candidate_canonical_perm {n : ℕ} (blocks : List ℕ) (C : Finset (Fin n))
    (hitMask z cmask : ℕ)
    (hblocks : ∀ b ∈ blocks, b < 2 ^ n)
    (hlinear : ∀ B ∈ blocks.map (decode n), (B ∩ C).card ≤ 1)
    (hhit : hitMask = E19AtomicMask.hitMask n blocks (encode C))
    (hz : z = count (encode C &&& atomMask n blocks 0))
    (hcanon : canonicalSpec n blocks hitMask z cmask = true) :
    ∃ σ : Equiv.Perm (Fin n), C.map σ.toEmbedding = decode n cmask ∧
      ∀ B ∈ blocks.map (decode n), B.map σ.toEmbedding = B := by
  classical
  obtain ⟨hbnd,hcardcanon,hcountcanon⟩ := canonicalSpec_sound hblocks hcanon
  let D := decode n cmask
  have hcardC : C.card = count hitMask + z := by
    have hdec := card_eq_zero_add_hittypes (incType (blocks.map (decode n))) C
      (fun q hq => filter_card_le_one_of_linear blocks C hlinear hq)
    have hchit := count_hitMask blocks C
    rw [← hchit, ← hhit] at hdec
    have hzfilter : z = (C.filter fun x => incType (blocks.map (decode n)) x = 0).card := by
      rw [hz]
      exact count_typeIn C blocks 0 hblocks
    rw [← hzfilter] at hdec
    omega
  have hcard : C.card = D.card := by
    rw [hcardC, hcardcanon]
  have hfiber : ∀ q, (C.filter fun x => incType (blocks.map (decode n)) x = q).card =
      (D.filter fun x => incType (blocks.map (decode n)) x = q).card := by
    intro q
    by_cases hqR : q < 1 <<< blocks.length
    · have hleft := filter_card_eq_hit_indicator blocks C hlinear q
      rw [← hhit] at hleft
      have hzeroeq : (C.filter fun x => incType (blocks.map (decode n)) x = 0).card = z := by
        have hct := count_typeIn C blocks 0 hblocks
        exact hct.symm.trans hz.symm
      rw [hzeroeq] at hleft
      rw [hleft]
      exact (hcountcanon q hqR).symm
    · have hge : 1 <<< blocks.length ≤ q := le_of_not_gt hqR
      rw [filter_card_zero_of_type_ge blocks C hge, filter_card_zero_of_type_ge blocks D hge]
  exact canonicalize_candidate hcard hfiber


theorem hitScan_lt (blocks : List ℕ) (c : ℕ) :
    ∀ (vs : List ℕ) (acc : ℕ), acc < 2 ^ (1 <<< blocks.length) →
      hitScan blocks c vs acc < 2 ^ (1 <<< blocks.length) := by
  intro vs
  induction vs with
  | nil =>
    intro acc hacc
    exact hacc
  | cons v vs ih =>
    intro acc hacc
    unfold hitScan
    by_cases hv : c.testBit v && typeMask blocks v != 0
    · rw [if_pos hv]
      apply ih
      have ht : typeMask blocks v < 2 ^ blocks.length := typeMask_lt blocks v
      have hbit : (1 <<< typeMask blocks v) < 2 ^ (1 <<< blocks.length) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
        exact Nat.pow_lt_pow_right (by decide) ht
      exact Nat.or_lt_two_pow hacc hbit
    · rw [if_neg hv]
      exact ih acc hacc

theorem hitMask_lt (n : ℕ) (blocks : List ℕ) (c : ℕ) :
    hitMask n blocks c < 2 ^ (1 <<< blocks.length) := by
  unfold hitMask
  exact hitScan_lt blocks c (List.range n) 0 (Nat.two_pow_pos _)


def pairwiseHit (R hitMask : ℕ) : Bool :=
  (List.range R).all fun q1 =>
    (List.range R).all fun q2 =>
      if hitMask.testBit q1 && hitMask.testBit q2 && q1 != q2 then
        (q1 &&& q2) == 0
      else true

theorem pairwiseHit_sound {R hitMask q1 q2 : ℕ}
    (h : pairwiseHit R hitMask = true)
    (hq1 : q1 < R) (hq2 : q2 < R)
    (hb1 : hitMask.testBit q1 = true) (hb2 : hitMask.testBit q2 = true)
    (hne : q1 ≠ q2) :
    q1 &&& q2 = 0 := by
  unfold pairwiseHit at h
  have h1 := List.all_eq_true.mp h q1 (List.mem_range.mpr hq1)
  have h2 := List.all_eq_true.mp h1 q2 (List.mem_range.mpr hq2)
  rw [hb1, hb2, bne_iff_ne.mpr hne] at h2
  simp at h2
  exact h2



theorem count_mono {a b : ℕ} (h : ∀ j, a.testBit j = true → b.testBit j = true) :
    count a ≤ count b := by
  have ha := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := a))
  have hb := List.toFinset_card_of_nodup (Nat.bitIndices_nodup (n := b))
  rw [count, count, ← ha, ← hb]
  apply Finset.card_le_card
  intro j hj
  simp only [List.mem_toFinset, Nat.mem_bitIndices] at hj ⊢
  exact h j hj

theorem count_pos_of_testBit {m j : ℕ} (h : m.testBit j = true) : 0 < count m := by
  have hj : j ∈ m.bitIndices := Nat.mem_bitIndices.mpr h
  have : m.bitIndices ≠ [] := by
    intro he
    rw [he] at hj
    simp at hj
  rw [count]
  exact List.length_pos_iff.mpr this

theorem card_eq_count_hitMask_add_zero {n : ℕ} (blocks : List ℕ) (C : Finset (Fin n))
    (hlinear : ∀ B ∈ blocks.map (decode n), (B ∩ C).card ≤ 1) :
    C.card = count (hitMask n blocks (encode C)) +
      (C.filter fun x => incType (blocks.map (decode n)) x = 0).card := by
  have hdec := card_eq_zero_add_hittypes (incType (blocks.map (decode n))) C
    (fun q hq => filter_card_le_one_of_linear blocks C hlinear hq)
  have hchit := count_hitMask blocks C
  rw [← hchit] at hdec
  omega

theorem card_eq_count_hitMask_add_z {n : ℕ} (blocks : List ℕ) (C : Finset (Fin n))
    (hblocks : ∀ b ∈ blocks, b < 2 ^ n)
    (hlinear : ∀ B ∈ blocks.map (decode n), (B ∩ C).card ≤ 1) :
    C.card = count (hitMask n blocks (encode C)) +
      count (encode C &&& atomMask n blocks 0) := by
  rw [card_eq_count_hitMask_add_zero blocks C hlinear, count_typeIn C blocks 0 hblocks]

def presentHit (n : ℕ) (blocks : List ℕ) (R hitMask : ℕ) : Bool :=
  (List.range R).all fun q =>
    if hitMask.testBit q then decide (0 < count (atomMask n blocks q)) else true

theorem presentHit_sound {n : ℕ} {blocks : List ℕ} {R hitMask q : ℕ}
    (h : presentHit n blocks R hitMask = true) (hq : q < R)
    (hb : hitMask.testBit q = true) :
    0 < count (atomMask n blocks q) := by
  unfold presentHit at h
  have hqcheck := List.all_eq_true.mp h q (List.mem_range.mpr hq)
  rw [hb] at hqcheck
  exact of_decide_eq_true hqcheck

def structuralHit (n : ℕ) (blocks : List ℕ) (hitMask : ℕ) : Bool :=
  let R := 1 <<< blocks.length
  !(hitMask.testBit 0) &&
  pairwiseHit R hitMask &&
  presentHit n blocks R hitMask

def validPattern (n M : ℕ) (blocks : List ℕ) (hitMask z : ℕ) : Bool :=
  structuralHit n blocks hitMask &&
  decide (z ≤ count (atomMask n blocks 0)) &&
  decide (3 ≤ count hitMask + z) &&
  decide (count hitMask + z ≤ M) &&
  blocks.all (fun u => decide (count hitMask + z ≤ count u)) &&
  decide (blocks ≠ [] ∨ z = M)


theorem validPattern_of_candidate {n M : ℕ} (blocks : List ℕ) (C : Finset (Fin n))
    (hblocks : ∀ b ∈ blocks, b < 2 ^ n)
    (hlinear : ∀ B ∈ blocks.map (decode n), (B ∩ C).card ≤ 1)
    (s3 : 3 ≤ C.card) (sM : C.card ≤ M)
    (horder : ∀ u ∈ blocks, C.card ≤ count u)
    (hstart : blocks = [] → C.card = M) :
    validPattern n M blocks (hitMask n blocks (encode C))
      (count (encode C &&& atomMask n blocks 0)) = true := by
  classical
  set hm := hitMask n blocks (encode C) with hmeq
  set z := count (encode C &&& atomMask n blocks 0) with hzdef
  have h0 : hm.testBit 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro hbit
    have hx := (testBit_hitMask_encode blocks C).mp hbit
    exact hx.1 rfl
  have hpair : pairwiseHit (1 <<< blocks.length) hm = true := by
    unfold pairwiseHit
    rw [List.all_eq_true]
    intro q1 hq1
    rw [List.all_eq_true]
    intro q2 hq2
    by_cases htrig : hm.testBit q1 && hm.testBit q2 && q1 != q2
    · rw [if_pos htrig]
      have hb1 : hm.testBit q1 = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp htrig).1).1
      have hb2 : hm.testBit q2 = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp htrig).1).2
      have hne : q1 ≠ q2 := bne_iff_ne.mp (Bool.and_eq_true_iff.mp htrig).2
      obtain ⟨_,x,hxC,htx⟩ := (testBit_hitMask_encode blocks C).mp hb1
      obtain ⟨_,y,hyC,hty⟩ := (testBit_hitMask_encode blocks C).mp hb2
      have hxy : x ≠ y := by
        intro hxyeq
        apply hne
        rw [← htx, ← hty, hxyeq]
      have hd := disjoint_incType_of_linearity hlinear hxC hyC hxy
      rw [htx, hty] at hd
      exact beq_iff_eq.mpr hd
    · rw [if_neg htrig]
  have hpresent : presentHit n blocks (1 <<< blocks.length) hm = true := by
    unfold presentHit
    rw [List.all_eq_true]
    intro q hq
    by_cases hb : hm.testBit q = true
    · rw [hb]
      obtain ⟨_,x,hxC,htx⟩ := (testBit_hitMask_encode blocks C).mp hb
      have htype : typeMask blocks x.val = q := by
        rw [← incType_eq_typeMask blocks x]
        exact htx
      have hbit : (atomMask n blocks q).testBit x.val = true :=
        (testBit_atomMask blocks q x.isLt).mpr htype
      exact decide_eq_true (count_pos_of_testBit hbit)
    · have hbfalse : hm.testBit q = false := Bool.eq_false_iff.mpr hb
      rw [hbfalse]
      simp
  have hzle : z ≤ count (atomMask n blocks 0) := by
    rw [hzdef]
    apply count_mono
    intro j hj
    rw [Nat.testBit_and, Bool.and_eq_true] at hj
    exact hj.2
  have hcard : C.card = count hm + z := card_eq_count_hitMask_add_z blocks C hblocks hlinear
  have hcardfull : C.card = count (hitMask n blocks (encode C)) +
      count (encode C &&& atomMask n blocks 0) :=
    card_eq_count_hitMask_add_z blocks C hblocks hlinear
  have hstruct : structuralHit n blocks hm = true := by
    unfold structuralHit
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, hpair⟩, hpresent⟩
    rw [h0]
    rfl
  simp only [validPattern, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨hstruct, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact decide_eq_true hzle
  · exact decide_eq_true (by omega)
  · exact decide_eq_true (by omega)
  · rw [List.all_eq_true]
    intro u hu
    exact decide_eq_true (by have ho := horder u hu; omega)
  · by_cases hempty : blocks = []
    · subst blocks
      have hzcard : z = C.card := by
        rw [hzdef]
        rw [count_typeIn C ([] : List ℕ) 0 (by simp)]
        simp [incType]
      exact decide_eq_true (Or.inr (hzcard.trans (hstart rfl)))
    · exact decide_eq_true (Or.inl hempty)


theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro A B eq
  simpa only [decode_encode] using congrArg (decode n) eq

theorem encode_eq_zero {n : ℕ} (A : Finset (Fin n)) : encode A = 0 ↔ A = ∅ := by
  have zero : encode (∅ : Finset (Fin n)) = 0 := rfl
  rw [← zero,encode_injective.eq_iff]

theorem encode_nonzero_iff {n : ℕ} (A : Finset (Fin n)) : encode A ≠ 0 ↔ A.Nonempty := by
  rw [ne_eq,encode_eq_zero,nonempty_iff_ne_empty]

theorem inter_nonzero_iff {n : ℕ} (A B : Finset (Fin n)) :
    (encode A &&& encode B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode_inter,encode_nonzero_iff]

theorem encode_pair {n : ℕ} (i j : Fin n) (hne : i ≠ j) :
    encode {i,j} = 2^i.val ||| 2^j.val := by
  simp [encode,fold_insert,hne]

theorem pair_mask_iff {n : ℕ} (A : Finset (Fin n)) :
    A.card = 2 ↔ ∃ i j : Fin n, i < j ∧ encode A = 2^i.val ||| 2^j.val := by
  constructor
  · intro h
    obtain ⟨i,j,hn,rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo|hi
    · exact ⟨i,j,lo,encode_pair i j hn⟩
    · exact ⟨j,i,hi,(encode_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i,j,lo,e⟩
    have eq : A = {i,j} := encode_injective (e.trans (encode_pair i j lo.ne).symm)
    rw [eq,card_pair lo.ne]


theorem count_clear (m : ℕ) : count (clear m) = count m - 1 := by
  induction m using Nat.binaryRec with
  | zero => simp [count,clear]
  | bit b m ih =>
    cases b
    · by_cases h : m = 0
      · subst m; simp [count,clear]
      have pred : Nat.bit false m - 1 = Nat.bit true (m-1) := by
        change 2*m-1 = 2*(m-1)+1
        omega
      have eq : clear (Nat.bit false m) = Nat.bit false (clear m) := by
        simp only [clear,pred,Nat.land_bit,Bool.false_and]
      simpa only [eq,count,Nat.bitIndices_bit_false,List.length_map] using ih
    · have pred : Nat.bit true m - 1 = Nat.bit false m := by
        change 2*m+1-1 = 2*m
        omega
      have eq : clear (Nat.bit true m) = Nat.bit false m := by
        simp only [clear,pred,Nat.land_bit,Bool.true_and,Nat.and_self]
      rw [eq]
      simp only [count,Nat.bitIndices_bit_true,Nat.bitIndices_bit_false,List.length_cons,
        List.length_map,Nat.add_sub_cancel]

theorem count_zero_iff (m : ℕ) : count m = 0 ↔ m = 0 := by
  constructor
  · intro h
    have empty : m.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices m
    simpa only [empty,List.map_nil,List.sum_nil] using s.symm
  · rintro rfl
    simp [count]

theorem clear_zero_test (m : ℕ) : (clear m == 0) = decide (count m ≤ 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,← count_zero_iff,count_clear]
  omega

theorem clear_twice_test (m : ℕ) : (clear (clear m) != 0) = decide (3 ≤ count m) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,decide_eq_true_eq,ne_eq,← count_zero_iff,count_clear,count_clear]
  omega

structure TRow where
  blocks : List ℕ
  colBits : List ℕ
  extensions : List (ℕ × ℕ × ℕ)
  packed : ℕ
deriving Inhabited

inductive Tree where
  | leaf : Tree
  | node : Tree → TRow → Tree → Tree

def Tree.get : Tree → ℕ → Option TRow
  | .leaf, _ => none
  | .node l v r, k =>
    if k == 0 then some v else if k % 2 == 1 then l.get (k / 2) else r.get (k / 2 - 1)


def Tree.all (p : TRow → Bool) : Tree → Bool
  | .leaf => true
  | .node l v r => l.all p && p v && r.all p

theorem Tree.all_get {p : TRow → Bool} :
    ∀ {T : Tree} {k : ℕ} {r : TRow}, T.all p = true → T.get k = some r → p r = true
  | .leaf, _, _, _, h => by simp [Tree.get] at h
  | .node l v r', k, r, ha, h => by
    simp only [Tree.all, Bool.and_eq_true] at ha
    simp only [Tree.get] at h
    split at h
    · cases h; exact ha.1.2
    · split at h
      · exact Tree.all_get ha.1.1 h
      · exact Tree.all_get ha.2 h

theorem tree_all_node {p : TRow → Bool} {l : Tree} {v : TRow} {r : Tree}
    (hl : l.all p = true) (hv : p v = true) (hr : r.all p = true) :
    (Tree.node l v r).all p = true := by
  simp [Tree.all, hl, hv, hr]


def evens {α : Type*} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: xs => x :: evens xs

def odds {α : Type*} : List α → List α
  | [] => []
  | [_] => []
  | _ :: y :: xs => y :: odds xs

def buildBraunFuel : ℕ → List TRow → Tree
  | 0, _ => .leaf
  | _ + 1, [] => .leaf
  | fuel + 1, r :: rs => .node (buildBraunFuel fuel (evens rs)) r (buildBraunFuel fuel (odds rs))

def buildBraun (rows : List TRow) : Tree := buildBraunFuel rows.length rows

structure AEntry where
  hit : ℕ
  zero : ℕ
  dst : ℕ
  canon : ℕ

structure ARow where
  blocks : List ℕ
  entries : List AEntry

def atomEntryQ (n P : ℕ) (pre : List ARow) (T : Tree) (blocks : List ℕ) (e : AEntry) : Bool :=
  canonicalSpec n blocks e.hit e.zero e.canon &&
    if blocks.length < P then
      match pre[e.dst]? with
      | some dst => dst.blocks == blocks ++ [e.canon]
      | none => false
    else
      match T.get e.dst with
      | some dst => dst.blocks == blocks ++ [e.canon]
      | none => false

theorem count_eq_card (m : ℕ) : count m = m.bitIndices.toFinset.card := by
  rw [count, List.toFinset_card_of_nodup Nat.bitIndices_nodup]

theorem bitIndices_lor_toFinset (a b : ℕ) :
    (a ||| b).bitIndices.toFinset = a.bitIndices.toFinset ∪ b.bitIndices.toFinset := by
  ext x
  simp [Nat.testBit_lor]

theorem count_lor_of_disjoint {a b : ℕ} (h : a &&& b = 0) :
    count (a ||| b) = count a + count b := by
  have hunion := bitIndices_lor_toFinset a b
  have hdisj : Disjoint a.bitIndices.toFinset b.bitIndices.toFinset := by
    apply Finset.disjoint_left.mpr
    intro x xa xb
    have ta : a.testBit x = true := by simpa using xa
    have tb : b.testBit x = true := by simpa using xb
    have hboth : (a &&& b).testBit x = true := by
      simp [Nat.testBit_land, ta, tb]
    rw [h] at hboth
    simp at hboth
  rw [count_eq_card, count_eq_card, count_eq_card, hunion,
    Finset.card_union_of_disjoint hdisj]

def orTypes : List ℕ → ℕ
  | [] => 0
  | q :: qs => q ||| orTypes qs

theorem land_lor (q a b : ℕ) : q &&& (a ||| b) = (q &&& a) ||| (q &&& b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_land, Nat.testBit_lor]
  cases hq : q.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;> rfl

theorem land_orTypes_eq_zero_of_forall {q : ℕ} {L : List ℕ}
    (h : ∀ r ∈ L, q &&& r = 0) : q &&& orTypes L = 0 := by
  induction L with
  | nil => simp [orTypes]
  | cons r qs ih =>
    have hr0 : q &&& r = 0 := h r List.mem_cons_self
    have hrest : ∀ x ∈ qs, q &&& x = 0 := by
      intro x hx
      exact h x (List.mem_cons_of_mem r hx)
    rw [orTypes, land_lor, hr0, ih hrest]
    simp

theorem exists_testBit_of_ne_zero {q : ℕ} (hq : q ≠ 0) : ∃ i, q.testBit i = true := by
  by_contra h
  push_neg at h
  have hz : q = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hf : q.testBit i = false := Bool.eq_false_iff.mpr (h i)
    rw [hf]
    simp
  exact hq hz

theorem length_le_count_orTypes (L : List ℕ) (hnodup : L.Nodup)
    (hnonzero : ∀ q ∈ L, q ≠ 0)
    (hdiff : ∀ q ∈ L, ∀ r ∈ L, q ≠ r → q &&& r = 0) :
    L.length ≤ count (orTypes L) := by
  induction L with
  | nil => simp [orTypes]
  | cons q qs ih =>
    have hqne : q ≠ 0 := hnonzero q List.mem_cons_self
    obtain ⟨i,hi⟩ := exists_testBit_of_ne_zero hqne
    have hqpos : 0 < count q := count_pos_of_testBit hi
    have hqnotmem : q ∉ qs := (List.nodup_cons.mp hnodup).1
    have hdisjor : q &&& orTypes qs = 0 := by
      apply land_orTypes_eq_zero_of_forall
      intro r hr
      apply hdiff q List.mem_cons_self r (List.mem_cons_of_mem q hr)
      intro hqr
      rw [hqr] at hqnotmem
      exact hqnotmem hr
    have hqs : qs.length ≤ count (orTypes qs) := by
      apply ih (List.nodup_cons.mp hnodup).2
      · intro x hx
        exact hnonzero x (List.mem_cons_of_mem q hx)
      · intro x hx y hy hxy
        exact hdiff x (List.mem_cons_of_mem q hx) y (List.mem_cons_of_mem q hy) hxy
    rw [orTypes, count_lor_of_disjoint hdisjor, List.length_cons]
    omega

theorem count_le_of_lt_two_pow {x k : ℕ} (hx : x < 2 ^ k) : count x ≤ k := by
  rw [count_eq_card]
  have hsub : x.bitIndices.toFinset ⊆ Finset.range k := by
    intro j hj
    have hjbit : j ∈ x.bitIndices := by simpa using hj
    have hle : 2 ^ j ≤ x := Nat.two_pow_le_of_mem_bitIndices hjbit
    have hltpow : 2 ^ j < 2 ^ k := lt_of_le_of_lt hle hx
    have hjk : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hltpow
    exact Finset.mem_range.mpr hjk
  calc
    x.bitIndices.toFinset.card ≤ (Finset.range k).card := Finset.card_le_card hsub
    _ = k := by simp

theorem orTypes_lt_two_pow_four {L : List ℕ} (h : ∀ q ∈ L, q < 2 ^ 4) :
    orTypes L < 2 ^ 4 := by
  induction L with
  | nil => decide
  | cons q qs ih =>
    have hq : q < 2 ^ 4 := h q List.mem_cons_self
    have hqs : ∀ x ∈ qs, x < 2 ^ 4 := by
      intro x hx
      exact h x (List.mem_cons_of_mem q hx)
    rw [orTypes]
    exact Nat.or_lt_two_pow hq (ih hqs)



def hitPositions4 : List ℕ := List.range' 1 15

def maskOfPositions (L : List ℕ) : ℕ := (L.map fun q => 1 <<< q).sum

def smallHitMasks4 : List ℕ :=
  (List.range 5).flatMap fun len =>
    (List.sublistsLen len hitPositions4).map maskOfPositions



theorem count_le_four_of_pairwiseHit16 {hm : ℕ}
    (hb0 : hm.testBit 0 = false) (hh : hm < 2 ^ 16)
    (hp : pairwiseHit 16 hm = true) : count hm ≤ 4 := by
  have hq16 : ∀ q ∈ hm.bitIndices, q < 16 := by
    intro q hq
    have hbit : hm.testBit q = true := Nat.mem_bitIndices.mp hq
    have hle : 2 ^ q ≤ hm := Nat.two_pow_le_of_mem_bitIndices hq
    have hltpow : 2 ^ q < 2 ^ 16 := lt_of_le_of_lt hle hh
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hltpow
  have hnonzero : ∀ q ∈ hm.bitIndices, q ≠ 0 := by
    intro q hq hqz
    have hbit : hm.testBit q = true := Nat.mem_bitIndices.mp hq
    rw [hqz] at hbit
    rw [hb0] at hbit
    simp at hbit
  have hdiff : ∀ q ∈ hm.bitIndices, ∀ r ∈ hm.bitIndices, q ≠ r → q &&& r = 0 := by
    intro q hq r hr hne
    exact pairwiseHit_sound hp (hq16 q hq) (hq16 r hr)
      (Nat.mem_bitIndices.mp hq) (Nat.mem_bitIndices.mp hr) hne
  have hlenle := length_le_count_orTypes hm.bitIndices Nat.bitIndices_nodup hnonzero hdiff
  have hq16pow : ∀ q ∈ hm.bitIndices, q < 2 ^ 4 := by
    intro q hq
    exact hq16 q hq
  have horlt : orTypes hm.bitIndices < 2 ^ 4 := orTypes_lt_two_pow_four hq16pow
  have hcor : count (orTypes hm.bitIndices) ≤ 4 := count_le_of_lt_two_pow horlt
  exact le_trans hlenle hcor

theorem bitIndices_sublist_hitPositions4 {hm : ℕ}
    (hb0 : hm.testBit 0 = false) (hh : hm < 2 ^ 16) :
    hm.bitIndices.Sublist hitPositions4 := by
  have hsubset : hm.bitIndices ⊆ hitPositions4 := by
    intro q hq
    have hbit : hm.testBit q = true := Nat.mem_bitIndices.mp hq
    have hq0 : q ≠ 0 := by
      intro hqz
      rw [hqz, hb0] at hbit
      simp at hbit
    have hle : 2 ^ q ≤ hm := Nat.two_pow_le_of_mem_bitIndices hq
    have hltpow : 2 ^ q < 2 ^ 16 := lt_of_le_of_lt hle hh
    have hq16 : q < 16 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hltpow
    rw [hitPositions4, List.mem_range']
    refine ⟨q - 1, by omega, by omega⟩
  have hsubperm : hm.bitIndices.Subperm hitPositions4 :=
    Nat.bitIndices_nodup.subperm hsubset
  exact List.sublist_of_subperm_of_pairwise hsubperm Nat.bitIndices_sorted.pairwise
    (List.sortedLT_range' 1 15 (by decide : (1 : ℕ) ≠ 0)).pairwise

theorem maskOfPositions_bitIndices (hm : ℕ) :
    maskOfPositions hm.bitIndices = hm := by
  simp [maskOfPositions, Nat.shiftLeft_eq, one_mul]

theorem mem_smallHitMasks4_of_pairwise {hm : ℕ}
    (hb0 : hm.testBit 0 = false) (hh : hm < 2 ^ 16)
    (hp : pairwiseHit 16 hm = true) :
    hm ∈ smallHitMasks4 := by
  have hcount : count hm ≤ 4 := count_le_four_of_pairwiseHit16 hb0 hh hp
  have hlen4 : hm.bitIndices.length ≤ 4 := hcount
  have hlenrange : hm.bitIndices.length ∈ List.range 5 :=
    List.mem_range.mpr (Nat.lt_succ_of_le hlen4)
  have hsub : hm.bitIndices.Sublist hitPositions4 := bitIndices_sublist_hitPositions4 hb0 hh
  have hmemlen : hm.bitIndices ∈ List.sublistsLen hm.bitIndices.length hitPositions4 :=
    List.mem_sublistsLen.mpr ⟨hsub, rfl⟩
  have hmemsmall : maskOfPositions hm.bitIndices ∈ smallHitMasks4 := by
    unfold smallHitMasks4
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨hm.bitIndices.length, hlenrange, hm.bitIndices, hmemlen, rfl⟩
  rwa [maskOfPositions_bitIndices hm] at hmemsmall


def pairMasks4 : List ℕ := [0,2,4,6,8,16,18,20,22,24,32,36,64,66,128,256,258,260,262,264,272,274,276,278,280,288,292,320,322,384,512,516,528,532,576,1024,1026,1040,1042,1056,2048,2064,4096,4098,4100,4102,4104,8192,8196,16384,16386,32768]

def pairwiseHitFast (hitMask : ℕ) : Bool :=
  hitMask.bitIndices.all fun q1 =>
    hitMask.bitIndices.all fun q2 =>
      if q1 != q2 then (q1 &&& q2) == 0 else true

theorem pairwiseHitFast_of_pairwiseHit16 {hm : ℕ}
    (hh : hm < 2 ^ 16) (hp : pairwiseHit 16 hm = true) :
    pairwiseHitFast hm = true := by
  unfold pairwiseHitFast
  rw [List.all_eq_true]
  intro q1 hq1
  rw [List.all_eq_true]
  intro q2 hq2
  by_cases hne : q1 = q2
  · simp [hne]
  · have hb1 : hm.testBit q1 = true := Nat.mem_bitIndices.mp hq1
    have hb2 : hm.testBit q2 = true := Nat.mem_bitIndices.mp hq2
    have hq1lt : q1 < 16 := by
      have hle : 2 ^ q1 ≤ hm := Nat.two_pow_le_of_mem_bitIndices hq1
      have hltpow : 2 ^ q1 < 2 ^ 16 := lt_of_le_of_lt hle hh
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hltpow
    have hq2lt : q2 < 16 := by
      have hle : 2 ^ q2 ≤ hm := Nat.two_pow_le_of_mem_bitIndices hq2
      have hltpow : 2 ^ q2 < 2 ^ 16 := lt_of_le_of_lt hle hh
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hltpow
    have hz := pairwiseHit_sound hp hq1lt hq2lt hb1 hb2 hne
    simp [hne, hz]

def pairMasks4RefineCheck : Bool :=
  smallHitMasks4.all fun hm =>
    if pairwiseHitFast hm then pairMasks4.contains hm else true

theorem pairMasks4RefineCheck_true : pairMasks4RefineCheck = true := by
  decide +kernel

theorem pairMasks4_complete {hm : ℕ}
    (hb0 : hm.testBit 0 = false) (hh : hm < 2 ^ 16)
    (hp : pairwiseHit 16 hm = true) :
    hm ∈ pairMasks4 := by
  have hsmall : hm ∈ smallHitMasks4 := mem_smallHitMasks4_of_pairwise hb0 hh hp
  have z := List.all_eq_true.mp pairMasks4RefineCheck_true hm hsmall
  have hfast := pairwiseHitFast_of_pairwiseHit16 hh hp
  rw [hfast] at z
  exact List.contains_iff_mem.mp z

def minCountWithM (M : ℕ) : List ℕ → ℕ
  | [] => M
  | u :: us => min (count u) (minCountWithM M us)

theorem le_minCountWithM {x M : ℕ} {blocks : List ℕ}
    (hM : x ≤ M) (hall : ∀ u ∈ blocks, x ≤ count u) :
    x ≤ minCountWithM M blocks := by
  induction blocks with
  | nil => exact hM
  | cons u us ih =>
    simp only [minCountWithM]
    exact le_min_iff.mpr ⟨hall u List.mem_cons_self,
      ih (fun v hv => hall v (List.mem_cons_of_mem u hv))⟩

def zLo (hitMask : ℕ) : ℕ := 3 - count hitMask

def zHi (n M : ℕ) (blocks : List ℕ) (hitMask : ℕ) : ℕ :=
  min (count (atomMask n blocks 0)) (minCountWithM M blocks - count hitMask)

def zCandidates (n M : ℕ) (blocks : List ℕ) (hitMask : ℕ) : List ℕ :=
  if zLo hitMask ≤ zHi n M blocks hitMask then
    (List.range (zHi n M blocks hitMask + 1 - zLo hitMask)).map fun z => zLo hitMask + z
  else []

theorem mem_zCandidates_of_valid {n M z : ℕ} {blocks : List ℕ} {hitMask : ℕ}
    (hvalid : validPattern n M blocks hitMask z = true) :
    z ∈ zCandidates n M blocks hitMask := by
  simp only [validPattern, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  have hz0 : z ≤ count (atomMask n blocks 0) := hvalid.1.1.1.1.2
  have h3 : 3 ≤ count hitMask + z := hvalid.1.1.1.2
  have hM : count hitMask + z ≤ M := hvalid.1.1.2
  have hall : ∀ u ∈ blocks, count hitMask + z ≤ count u := hvalid.1.2
  have hmincount : count hitMask + z ≤ minCountWithM M blocks :=
    le_minCountWithM hM hall
  have hsub : z ≤ minCountWithM M blocks - count hitMask := by omega
  have hzhi : z ≤ zHi n M blocks hitMask := by
    unfold zHi
    exact le_min_iff.mpr ⟨hz0,hsub⟩
  have hzlo : zLo hitMask ≤ z := by
    unfold zLo
    omega
  unfold zCandidates
  rw [if_pos (le_trans hzlo hzhi)]
  simp only [List.mem_map, List.mem_range]
  refine ⟨z - zLo hitMask, ?_, ?_⟩ <;> omega



def structuralHitCand (n : ℕ) (blocks : List ℕ) (hitMask : ℕ) : Bool :=
  if blocks.length = 4 then presentHit n blocks 16 hitMask else structuralHit n blocks hitMask

def validPatternCand (n M : ℕ) (blocks : List ℕ) (hitMask z : ℕ) : Bool :=
  structuralHitCand n blocks hitMask &&
  decide (z ≤ count (atomMask n blocks 0)) &&
  decide (3 ≤ count hitMask + z) &&
  decide (count hitMask + z ≤ M) &&
  blocks.all (fun u => decide (count hitMask + z ≤ count u)) &&
  decide (blocks ≠ [] ∨ z = M)

theorem validPatternCand_of_valid {n M z : ℕ} {blocks : List ℕ} {hitMask : ℕ}
    (hvalid : validPattern n M blocks hitMask z = true) :
    validPatternCand n M blocks hitMask z = true := by
  simp only [validPattern, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  have hstruct : structuralHit n blocks hitMask = true := hvalid.1.1.1.1.1
  have hpresent : presentHit n blocks (1 <<< blocks.length) hitMask = true := by
    unfold structuralHit at hstruct
    simp only [Bool.and_eq_true] at hstruct
    exact hstruct.2
  have hfast : structuralHitCand n blocks hitMask = true := by
    unfold structuralHitCand
    by_cases hlen : blocks.length = 4
    · rw [if_pos hlen]
      rw [hlen] at hpresent
      exact hpresent
    · rw [if_neg hlen]
      exact hstruct
  simp only [validPatternCand, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨hfast,hvalid.1.1.1.1.2⟩,hvalid.1.1.1.2⟩,hvalid.1.1.2⟩,hvalid.1.2⟩,hvalid.2⟩


def entryKey (e : AEntry) : ℕ × ℕ := (e.hit, e.zero)

def validKeys (n M : ℕ) (blocks : List ℕ) (hitMask : ℕ) : List (ℕ × ℕ) :=
  (zCandidates n M blocks hitMask).filterMap fun z =>
    if validPatternCand n M blocks hitMask z then some (hitMask, z) else none


def hitCandidates (blocks : List ℕ) : List ℕ :=
  if blocks.length = 4 then pairMasks4 else List.range (1 <<< (1 <<< blocks.length))

def allValidKeys (n M : ℕ) (blocks : List ℕ) : List (ℕ × ℕ) :=
  (hitCandidates blocks).flatMap fun hitMask => validKeys n M blocks hitMask

theorem mem_validKeys_of_valid {n M z : ℕ} {blocks : List ℕ} {hitMask : ℕ}
    (hvalid : validPattern n M blocks hitMask z = true) :
    (hitMask, z) ∈ validKeys n M blocks hitMask := by
  simp only [validKeys, List.mem_filterMap]
  refine ⟨z, mem_zCandidates_of_valid hvalid, ?_⟩
  simp [validPatternCand_of_valid hvalid]

theorem mem_allValidKeys_of_valid {n M z : ℕ} {blocks : List ℕ} {hitMask : ℕ}
    (hcand : hitMask ∈ hitCandidates blocks)
    (hvalid : validPattern n M blocks hitMask z = true) :
    (hitMask, z) ∈ allValidKeys n M blocks := by
  simp only [allValidKeys, List.mem_flatMap]
  exact ⟨hitMask,hcand,mem_validKeys_of_valid hvalid⟩


def atomEntryMatches (n P : ℕ) (pre : List ARow) (T : Tree) (blocks : List ℕ)
    (hitMask z : ℕ) (e : AEntry) : Bool :=
  e.hit == hitMask && e.zero == z && atomEntryQ n P pre T blocks e

def atomicRowQ (n M P : ℕ) (pre : List ARow) (T : Tree) (row : ARow) : Bool :=
  row.blocks.all (· < (1 <<< n)) &&
    row.entries.all (atomEntryQ n P pre T row.blocks) &&
    (row.entries.map entryKey == allValidKeys n M row.blocks)

theorem all_range_at {p : ℕ → Bool} {limit q : ℕ}
    (h : (List.range limit).all p = true) (hq : q < limit) : p q = true :=
  List.all_eq_true.mp h q (List.mem_range.mpr hq)

theorem atomEntryMatches_sound {n P : ℕ} {pre : List ARow} {T : Tree} {blocks : List ℕ}
    {hitMask z : ℕ} {entries : List AEntry}
    (h : entries.any (atomEntryMatches n P pre T blocks hitMask z) = true) :
    ∃ e ∈ entries, e.hit = hitMask ∧ e.zero = z ∧ atomEntryQ n P pre T blocks e = true := by
  rw [List.any_eq_true] at h
  obtain ⟨e,he,hcheck⟩ := h
  unfold atomEntryMatches at hcheck
  rw [Bool.and_eq_true, Bool.and_eq_true] at hcheck
  exact ⟨e,he,beq_iff_eq.mp hcheck.1.1,beq_iff_eq.mp hcheck.1.2,hcheck.2⟩


def tstate (n : ℕ) (row : TRow) : Finset (Finset (Fin n)) :=
  row.blocks.toFinset.image (decode n)

def InTree (T : Tree) := {r : TRow // ∃ k, T.get k = some r}

theorem atomic_pre_step {n M P : ℕ} {pre : List ARow} {T : Tree}
    (hall : pre.all (atomicRowQ n M P pre T) = true) (row : ARow) (hrow : row ∈ pre)
    (Ws : List (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hbl : row.blocks = Ws.map fun A => encode (A.map e.toEmbedding))
    (B : Finset (Fin n)) (s3 : 3 ≤ B.card) (sM : B.card ≤ M)
    (linear : ∀ U ∈ Ws, (B ∩ U).card ≤ 1)
    (horderWs : ∀ U ∈ Ws, B.card ≤ U.card)
    (hstart : Ws = [] → B.card = M) :
    (Ws.length < P → ∃ row' ∈ pre, ∃ e' : Fin n ≃ Fin n,
      row'.blocks = (Ws ++ [B]).map fun A => encode (A.map e'.toEmbedding)) ∧
    (P ≤ Ws.length → ∃ (d : InTree T) (e' : Fin n ≃ Fin n),
      tstate n d.val = (Ws ++ [B]).toFinset.image (Finset.map e'.toEmbedding)) := by
  classical
  have q := List.all_eq_true.mp hall row hrow
  unfold atomicRowQ at q
  rw [Bool.and_eq_true, Bool.and_eq_true] at q
  obtain ⟨⟨hb,hentryall⟩,hkeyeq⟩ := q
  have hlen : row.blocks.length = Ws.length := by rw [hbl, List.length_map]
  have hblocks : ∀ u ∈ row.blocks, u < 2 ^ n := by
    intro u hu
    have hbv := of_decide_eq_true (List.all_eq_true.mp hb u hu)
    rwa [Nat.shiftLeft_eq, one_mul] at hbv
  let B0 := B.map e.toEmbedding
  have hcardB0 : B0.card = B.card := by simp [B0]
  have lin' : ∀ U ∈ row.blocks.map (decode n), (U ∩ B0).card ≤ 1 := by
    intro U hU
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hU
    rw [hbl, List.mem_map] at hu
    obtain ⟨A,hA,rfl⟩ := hu
    rw [decode_encode, ← Finset.map_inter, Finset.card_map]
    have hl := linear A hA
    rw [Finset.inter_comm B A] at hl
    exact hl
  have s3' : 3 ≤ B0.card := by omega
  have sM' : B0.card ≤ M := by omega
  let hm := hitMask n row.blocks (encode B0)
  let z := count (encode B0 &&& atomMask n row.blocks 0)
  have hmdef : hm = hitMask n row.blocks (encode B0) := rfl
  have hzdef : z = count (encode B0 &&& atomMask n row.blocks 0) := rfl
  have hstartB0 : row.blocks = [] → B0.card = M := by
    intro hempty
    have wslen0 : Ws.length = 0 := by
      rw [← hlen, hempty]
      rfl
    have wsempty : Ws = [] := List.length_eq_zero_iff.mp wslen0
    rw [hcardB0]
    exact hstart wsempty
  have horderB0 : ∀ u ∈ row.blocks, B0.card ≤ count u := by
    intro u hu
    rw [hbl, List.mem_map] at hu
    obtain ⟨A,hA,rfl⟩ := hu
    have ho := horderWs A hA
    have hc := count_encode (A.map e.toEmbedding)
    have hmcard : (A.map e.toEmbedding).card = A.card := Finset.card_map _
    omega
  have hvalid : validPattern n M row.blocks hm z = true := by
    have hv := validPattern_of_candidate row.blocks B0 hblocks lin' s3' sM' horderB0 hstartB0
    rwa [← hmdef, ← hzdef] at hv
  have hmbound : hm < 1 <<< (1 <<< row.blocks.length) := by
    have hlt := hitMask_lt n row.blocks (encode B0)
    simpa only [Nat.shiftLeft_eq, one_mul] using hlt
  have hzcardbound : z ≤ B0.card := by
    have hct := count_typeIn B0 row.blocks 0 hblocks
    have hfilter : (B0.filter fun x => incType (row.blocks.map (decode n)) x = 0).card ≤ B0.card :=
      Finset.card_filter_le _ _
    rw [hzdef]
    omega
  have hzlt : z < min n M + 1 := by
    have hb0n : B0.card ≤ n := by
      simpa using Finset.card_le_univ B0
    omega
  have hstructvalid : structuralHit n row.blocks hm = true := by
    simp only [validPattern, Bool.and_eq_true] at hvalid
    exact hvalid.1.1.1.1.1
  have hb0pair : hm.testBit 0 = false ∧ pairwiseHit (1 <<< row.blocks.length) hm = true := by
    unfold structuralHit at hstructvalid
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hstructvalid
    exact ⟨hstructvalid.1.1, hstructvalid.1.2⟩
  have hcand : hm ∈ hitCandidates row.blocks := by
    by_cases hlen4 : row.blocks.length = 4
    · rw [hitCandidates, if_pos hlen4]
      apply pairMasks4_complete hb0pair.1
      · have hmb16 := hmbound
        rw [hlen4] at hmb16
        norm_num [Nat.shiftLeft_eq] at hmb16
        exact hmb16
      · have hp16 := hb0pair.2
        rw [hlen4] at hp16
        exact hp16
    · rw [hitCandidates, if_neg hlen4]
      exact List.mem_range.mpr hmbound
  have hkeyvalid : (hm,z) ∈ allValidKeys n M row.blocks :=
    mem_allValidKeys_of_valid hcand hvalid
  have hkeys : row.entries.map entryKey = allValidKeys n M row.blocks :=
    beq_iff_eq.mp hkeyeq
  rw [← hkeys] at hkeyvalid
  obtain ⟨ae,hae,hkey⟩ := List.mem_map.mp hkeyvalid
  have aehit : ae.hit = hm := congrArg Prod.fst hkey
  have aezero : ae.zero = z := congrArg Prod.snd hkey
  have hentry : atomEntryQ n P pre T row.blocks ae = true :=
    List.all_eq_true.mp hentryall ae hae
  unfold atomEntryQ at hentry
  rw [Bool.and_eq_true] at hentry
  obtain ⟨hcanon,hdstcheck⟩ := hentry
  obtain ⟨hbnd,hcardcanon,hcountcanon⟩ := canonicalSpec_sound hblocks hcanon
  obtain ⟨σ,hmapB0,hfix⟩ := candidate_canonical_perm row.blocks B0 ae.hit ae.zero ae.canon
    hblocks lin' aehit aezero hcanon
  let e' := e.trans σ
  have hmapws : (Ws.map fun A => encode (A.map e'.toEmbedding)) =
      Ws.map fun A => encode (A.map e.toEmbedding) := by
    rw [List.map_eq_map_iff]
    intro A hA
    have hmemEnc : encode (A.map e.toEmbedding) ∈ row.blocks := by
      rw [hbl]
      exact List.mem_map_of_mem hA
    have hmemDec : A.map e.toEmbedding ∈ row.blocks.map (decode n) := by
      refine List.mem_map.mpr ⟨encode (A.map e.toEmbedding), hmemEnc, ?_⟩
      rw [decode_encode]
    have hfixed := hfix (A.map e.toEmbedding) hmemDec
    calc
      encode (A.map e'.toEmbedding) = encode ((A.map e.toEmbedding).map σ.toEmbedding) := by
        congr 1
        rw [Finset.map_map]
        rfl
      _ = encode (A.map e.toEmbedding) := by rw [hfixed]
  have hmapBenc : encode (B.map e'.toEmbedding) = ae.canon := by
    calc
      encode (B.map e'.toEmbedding) = encode ((B.map e.toEmbedding).map σ.toEmbedding) := by
        congr 1
        rw [Finset.map_map]
        rfl
      _ = encode (decode n ae.canon) := by rw [hmapB0]
      _ = ae.canon := encode_decode hbnd
  have hnewlist : row.blocks ++ [ae.canon] =
      (Ws ++ [B]).map fun A => encode (A.map e'.toEmbedding) := by
    rw [hbl, List.map_append, List.map_cons, List.map_nil, hmapws, hmapBenc]
  constructor
  · intro hP
    have hcond : row.blocks.length < P := by omega
    rw [if_pos hcond] at hdstcheck
    cases hget : pre[ae.dst]? with
    | none =>
      rw [hget] at hdstcheck
      simp at hdstcheck
    | some dst =>
      rw [hget] at hdstcheck
      have hdstmem : dst ∈ pre := List.mem_of_getElem? hget
      refine ⟨dst,hdstmem,e', ?_⟩
      have hbeq := beq_iff_eq.mp hdstcheck
      rw [hbeq, hnewlist]
  · intro hP
    have hcond : ¬ row.blocks.length < P := by omega
    rw [if_neg hcond] at hdstcheck
    cases hget : T.get ae.dst with
    | none =>
      rw [hget] at hdstcheck
      simp at hdstcheck
    | some dst =>
      rw [hget] at hdstcheck
      refine ⟨⟨dst,ae.dst,hget⟩,e', ?_⟩
      have hbeq := beq_iff_eq.mp hdstcheck
      rw [tstate, hbeq, hnewlist]
      ext X
      simp only [tstate, Finset.mem_image, List.mem_toFinset, List.mem_map, List.mem_append,
        List.mem_cons, List.mem_nil_iff, or_false]
      constructor
      · rintro ⟨m,⟨A,hA,rfl⟩,rfl⟩
        exact ⟨A,hA,(decode_encode _).symm⟩
      · rintro ⟨A,hA,rfl⟩
        exact ⟨encode (A.map e'.toEmbedding),⟨A,hA,rfl⟩,decode_encode _⟩


theorem take_succ_eq {α : Type*} (ws : List α) (k : ℕ) (hk : k < ws.length) :
    ws.take k ++ [ws[k]] = ws.take (k+1) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  rfl


theorem atomic_chain {n M P : ℕ} {pre : List ARow} {T : Tree}
    (hall : pre.all (atomicRowQ n M P pre T) = true)
    (row0 : ARow) (hrow0 : row0 ∈ pre) (hrow0empty : row0.blocks = [])
    (hP : 1 ≤ P)
    (b : Finset (Fin n)) (hbM : b.card = M) (hM : 3 ≤ M)
    (ws : List (Finset (Fin n))) (hlen : ws.length = P)
    (size : ∀ B ∈ ws, 3 ≤ B.card ∧ B.card ≤ M)
    (order : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, ws[k].card ≤ U.card)
    (linear : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, (ws[k] ∩ U).card ≤ 1) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      tstate n d.val = (b :: ws).toFinset.image (Finset.map e.toEmbedding) := by
  have step0 := atomic_pre_step hall row0 hrow0 [] (Equiv.refl (Fin n)) (by simpa [hrow0empty])
    b (by omega) (by omega) (by intro U hU; simp at hU) (by intro U hU; simp at hU) (by intro _; exact hbM)
  have base0 := step0.1 (by simp; omega)
  have claim : ∀ k, k < P → ∃ row ∈ pre, ∃ e : Fin n ≃ Fin n,
      row.blocks = (b :: ws.take k).map fun A => encode (A.map e.toEmbedding) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact base0
    | succ k ih =>
      intro hk
      obtain ⟨row,hrow,e,hbl⟩ := ih (by omega)
      have hk' : k < ws.length := by omega
      have hs := size ws[k] (List.getElem_mem hk')
      have hlin := linear k hk'
      have st := atomic_pre_step hall row hrow (b :: ws.take k) e hbl ws[k] hs.1 hs.2 hlin
        (order k hk') (by intro h; simp at h)
      have hlt : (b :: ws.take k).length < P := by
        simp
        omega
      obtain ⟨row',hrow',e',hb'⟩ := st.1 hlt
      refine ⟨row',hrow',e', ?_⟩
      rw [hb', List.cons_append]
      rw [take_succ_eq ws k hk']
  obtain ⟨row,hrow,e,hbl⟩ := claim (P-1) (by omega)
  have hk' : P - 1 < ws.length := by omega
  have hs := size ws[P-1] (List.getElem_mem hk')
  have st := atomic_pre_step hall row hrow (b :: ws.take (P-1)) e hbl ws[P-1] hs.1 hs.2
    (linear (P-1) hk') (order (P-1) hk') (by intro h; simp at h)
  have hge : P ≤ (b :: ws.take (P-1)).length := by
    simp
    omega
  obtain ⟨d,e',hd⟩ := st.2 hge
  refine ⟨d,e', ?_⟩
  rw [hd, List.cons_append, take_succ_eq ws (P-1) hk',
    show P - 1 + 1 = ws.length by omega, List.take_length]


theorem witness_list_of_card_four {α : Type*} [DecidableEq α] {F : Finset α} {b : α}
    (hcard : F.card = 4) (hb : b ∈ F) :
    ∃ ws : List α, ws.length = 3 ∧ (b :: ws).Nodup ∧
      (∀ x ∈ ws, x ∈ F) ∧ (b :: ws).toFinset = F := by
  obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,rfl⟩ := Finset.card_eq_four.mp hcard
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · refine ⟨[y,z,w], by simp, ?_, ?_, ?_⟩
    · simp [hxy, hxz, hxw, hyz, hyw, hzw]
    · intro a ha
      simp at ha
      rcases ha with rfl|rfl|rfl <;> simp
    · ext a
      simp <;> try tauto
  · refine ⟨[x,z,w], by simp, ?_, ?_, ?_⟩
    · simp [hxy.symm, hxz, hxw, hyz, hyw, hzw]
    · intro a ha
      simp at ha
      rcases ha with rfl|rfl|rfl <;> simp
    · ext a
      simp <;> try tauto
  · refine ⟨[x,y,w], by simp, ?_, ?_, ?_⟩
    · simp [hxz.symm, hyz.symm, hxy, hxw, hyw, hzw]
    · intro a ha
      simp at ha
      rcases ha with rfl|rfl|rfl <;> simp
    · ext a
      simp <;> try tauto
  · refine ⟨[x,y,z], by simp, ?_, ?_, ?_⟩
    · simp [hxw.symm, hyw.symm, hzw.symm, hxy, hxz, hyz]
    · intro a ha
      simp at ha
      rcases ha with rfl|rfl|rfl <;> simp
    · ext a
      simp <;> try tauto


theorem not_mem_take {α : Type*} {ws : List α} (nd : ws.Nodup) (k : ℕ) (hk : k < ws.length) :
    ws[k] ∉ ws.take k := by
  intro h
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_take] at he
  have hi' : i < k := by simp at hi; omega
  have := (nd.getElem_inj_iff (i := i) (j := k) (hi := by omega) (hj := hk)).mp he
  omega

theorem sorted_order_step {n : ℕ} {ws : List (Finset (Fin n))} {b : Finset (Fin n)}
    (hsort : ws.Pairwise fun a b => b.card ≤ a.card)
    (hbmax : ∀ x ∈ ws, x.card ≤ b.card)
    (k : ℕ) (hk : k < ws.length) :
    ∀ U ∈ b :: ws.take k, ws[k].card ≤ U.card := by
  intro U hU
  rcases List.mem_cons.mp hU with rfl | hUtake
  · exact hbmax ws[k] (List.getElem_mem hk)
  · obtain ⟨i,hi,hieq⟩ := List.mem_iff_getElem.mp hUtake
    have hiws : i < ws.length := by
      have : i < (ws.take k).length := hi
      rw [List.length_take] at this
      omega
    have hrel := (List.pairwise_iff_getElem.mp hsort) i k hiws hk (by
      have : i < (ws.take k).length := hi
      rw [List.length_take] at this
      omega)
    have hui : (ws.take k)[i] = ws[i] := List.getElem_take
    rw [← hieq, hui]
    exact hrel

theorem atomic_reach_exact4 {n M : ℕ} (pre : List ARow) (T : Tree)
    (row0 : ARow) (hrow0 : row0 ∈ pre) (hrow0empty : row0.blocks = [])
    (hM : 3 ≤ M)
    (chkpre : pre.all (atomicRowQ n M 3 pre T) = true)
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlinear : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hlarge : (L.filter fun a => 3 ≤ a.card).card = 4)
    (hbL : b ∈ L) (hbM : b.card = M)
    (hbmax : ∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      tstate n d.val = (L.filter fun a => 3 ≤ a.card).image (Finset.map e.toEmbedding) := by
  classical
  let F := L.filter fun a => 3 ≤ a.card
  have hbF : b ∈ F := Finset.mem_filter.mpr ⟨hbL, by omega⟩
  obtain ⟨ws0,hlen0,wsnd0,wsF0,wsEq0⟩ := witness_list_of_card_four hlarge hbF
  let r : Finset (Fin n) → Finset (Fin n) → Prop := fun a b => b.card ≤ a.card
  let ws := ws0.insertionSort r
  haveI : Std.Total r := ⟨fun a b => le_total (b.card : ℕ) a.card⟩
  haveI : IsTrans (Finset (Fin n)) r := ⟨fun a b c hab hbc => le_trans hbc hab⟩
  have hperm : List.Perm ws ws0 := by
    dsimp [ws]
    exact List.perm_insertionSort r ws0
  have hlen : ws.length = 3 := by
    dsimp [ws]
    rw [List.length_insertionSort, hlen0]
  have wsnd : (b :: ws).Nodup := by
    have hb0 : b ∉ ws0 := (List.nodup_cons.mp wsnd0).1
    have hw0 : ws0.Nodup := (List.nodup_cons.mp wsnd0).2
    have hbn : b ∉ ws := by
      intro hbw
      exact hb0 ((List.mem_insertionSort r).mp hbw)
    have hwn : ws.Nodup := hperm.nodup_iff.mpr hw0
    exact List.nodup_cons.mpr ⟨hbn,hwn⟩
  have wsF : ∀ x ∈ ws, x ∈ F := by
    intro x hx
    exact wsF0 x ((List.mem_insertionSort r).mp hx)
  have wsEq : (b :: ws).toFinset = F := by
    have hp : List.Perm (b :: ws) (b :: ws0) := hperm.cons b
    rw [List.toFinset_eq_of_perm _ _ hp, wsEq0]
  have wsH : ∀ B ∈ ws, B ∈ L := by
    intro B hB
    exact (Finset.mem_filter.mp (wsF B hB)).1
  have ws3 : ∀ B ∈ ws, 3 ≤ B.card := by
    intro B hB
    exact (Finset.mem_filter.mp (wsF B hB)).2
  have wsize : ∀ B ∈ ws, 3 ≤ B.card ∧ B.card ≤ M := by
    intro B hB
    have hbig := ws3 B hB
    have hle := hbmax B (wsH B hB) hbig
    omega
  have hsorted : ws.Pairwise r := by
    dsimp [ws]
    exact List.pairwise_insertionSort r ws0
  have wmax : ∀ x ∈ ws, x.card ≤ b.card := by
    intro x hx
    exact hbmax x (wsH x hx) (ws3 x hx)
  have worder : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, ws[k].card ≤ U.card :=
    sorted_order_step hsorted wmax
  have bnot : b ∉ ws := (List.nodup_cons.mp wsnd).1
  have wnd : ws.Nodup := (List.nodup_cons.mp wsnd).2
  have wlinear : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k,
      (ws[k] ∩ U).card ≤ 1 := by
    intro k hk U hU
    have mk := List.getElem_mem hk
    rcases List.mem_cons.mp hU with rfl | hU
    · exact hlinear _ (wsH _ mk) _ hbL (fun h => bnot (h ▸ mk))
    · exact hlinear _ (wsH _ mk) _ (wsH _ (List.mem_of_mem_take hU))
        (fun h => not_mem_take wnd k hk (h ▸ hU))
  have base := atomic_chain chkpre row0 hrow0 hrow0empty (by norm_num) b hbM hM ws hlen wsize worder wlinear
  rwa [wsEq] at base


theorem atomic_reach_exactK {n M : ℕ} (K : ℕ) (pre : List ARow) (T : Tree)
    (row0 : ARow) (hrow0 : row0 ∈ pre) (hrow0empty : row0.blocks = [])
    (hK : 2 ≤ K) (hM : 3 ≤ M)
    (chkpre : pre.all (atomicRowQ n M (K - 1) pre T) = true)
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hlinear : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hlarge : (L.filter fun a => 3 ≤ a.card).card = K)
    (hbL : b ∈ L) (hbM : b.card = M)
    (hbmax : ∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) :
    ∃ (d : InTree T) (e : Fin n ≃ Fin n),
      tstate n d.val = (L.filter fun a => 3 ≤ a.card).image (Finset.map e.toEmbedding) := by
  classical
  let F := L.filter fun a => 3 ≤ a.card
  have hbF : b ∈ F := Finset.mem_filter.mpr ⟨hbL, by omega⟩
  let ws0 := (F.erase b).toList
  let r : Finset (Fin n) → Finset (Fin n) → Prop := fun a b => b.card ≤ a.card
  let ws := ws0.insertionSort r
  haveI : Std.Total r := ⟨fun a b => le_total (b.card : ℕ) a.card⟩
  haveI : IsTrans (Finset (Fin n)) r := ⟨fun a b c hab hbc => le_trans hbc hab⟩
  have hperm : List.Perm ws ws0 := by
    dsimp [ws]
    exact List.perm_insertionSort r ws0
  have hlen0 : ws0.length = K - 1 := by
    dsimp [ws0]
    rw [Finset.length_toList, Finset.card_erase_of_mem hbF, hlarge]
  have hlen : ws.length = K - 1 := by
    dsimp [ws]
    rw [List.length_insertionSort, hlen0]
  have wsnd : (b :: ws).Nodup := by
    have hb0 : b ∉ ws0 := by
      intro hbw
      dsimp [ws0] at hbw
      rw [Finset.mem_toList, Finset.mem_erase] at hbw
      exact hbw.1 rfl
    have hw0 : ws0.Nodup := by
      dsimp [ws0]
      exact Finset.nodup_toList _
    have hbn : b ∉ ws := by
      intro hbw
      exact hb0 ((List.mem_insertionSort r).mp hbw)
    have hwn : ws.Nodup := hperm.nodup_iff.mpr hw0
    exact List.nodup_cons.mpr ⟨hbn,hwn⟩
  have wsF : ∀ x ∈ ws, x ∈ F := by
    intro x hx
    have hx0 : x ∈ ws0 := (List.mem_insertionSort r).mp hx
    dsimp [ws0] at hx0
    rw [Finset.mem_toList, Finset.mem_erase] at hx0
    exact hx0.2
  have wsEq : (b :: ws).toFinset = F := by
    have hp : List.Perm (b :: ws) (b :: ws0) := hperm.cons b
    rw [List.toFinset_eq_of_perm _ _ hp]
    ext x
    simp only [List.mem_toFinset, List.mem_cons]
    constructor
    · rintro (rfl | hx)
      · exact hbF
      · dsimp [ws0] at hx
        rw [Finset.mem_toList, Finset.mem_erase] at hx
        exact hx.2
    · intro hx
      by_cases h : x = b
      · exact Or.inl h
      · refine Or.inr ?_
        dsimp [ws0]
        rw [Finset.mem_toList, Finset.mem_erase]
        exact ⟨h,hx⟩
  have wsH : ∀ B ∈ ws, B ∈ L := by
    intro B hB
    exact (Finset.mem_filter.mp (wsF B hB)).1
  have ws3 : ∀ B ∈ ws, 3 ≤ B.card := by
    intro B hB
    exact (Finset.mem_filter.mp (wsF B hB)).2
  have wsize : ∀ B ∈ ws, 3 ≤ B.card ∧ B.card ≤ M := by
    intro B hB
    have hbig := ws3 B hB
    have hle := hbmax B (wsH B hB) hbig
    omega
  have hsorted : ws.Pairwise r := by
    dsimp [ws]
    exact List.pairwise_insertionSort r ws0
  have wmax : ∀ x ∈ ws, x.card ≤ b.card := by
    intro x hx
    exact hbmax x (wsH x hx) (ws3 x hx)
  have worder : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k, ws[k].card ≤ U.card :=
    sorted_order_step hsorted wmax
  have bnot : b ∉ ws := (List.nodup_cons.mp wsnd).1
  have wnd : ws.Nodup := (List.nodup_cons.mp wsnd).2
  have wlinear : ∀ k (hk : k < ws.length), ∀ U ∈ b :: ws.take k,
      (ws[k] ∩ U).card ≤ 1 := by
    intro k hk U hU
    have mk := List.getElem_mem hk
    rcases List.mem_cons.mp hU with rfl | hU
    · exact hlinear _ (wsH _ mk) _ hbL (fun h => bnot (h ▸ mk))
    · exact hlinear _ (wsH _ mk) _ (wsH _ (List.mem_of_mem_take hU))
        (fun h => not_mem_take wnd k hk (h ▸ hU))
  have base := atomic_chain chkpre row0 hrow0 hrow0empty (by omega) b hbM hM ws hlen wsize worder wlinear
  rwa [wsEq] at base

def eligible {n : ℕ} (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

def bounded (n : ℕ) (row : TRow) : Bool := row.blocks.all (· < 2^n)


theorem row_colored_groups {n : Nat} (hn : 0 < n) (blocks : List Nat) (groups : List (List Nat))
    (hb : blocks.all (· < 2^n) = true) (hc : colorOK n blocks groups = true) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B, eligible (blocks.toFinset.image (decode n)) A →
      eligible (blocks.toFinset.image (decode n)) B → A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  simp only [colorOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨size,clean⟩,hbl⟩,pairs⟩ := hc
  have bound : ∀ u ∈ blocks, u < 2^n := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hb
  have covered (A : Finset (Fin n)) (hA : eligible (blocks.toFinset.image (decode n)) A) :
      ∃ g ∈ groups, encode A ∈ g := by
    have casted : (groups.any fun g => g.contains (encode A)) = true := by
      rcases hA with big | ⟨hpair,linear⟩
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp big
        have inList := List.mem_toFinset.mp hu
        rw [encode_decode (bound u inList)]
        exact hbl u inList
      · obtain ⟨i,j,lt,eq⟩ := (pair_mask_iff A).mp hpair
        have fit : fits blocks (encode A) = true := by
          simp only [fits,clear_zero_test,List.all_eq_true,decide_eq_true_eq]
          intro u hu
          have member : decode n u ∈ blocks.toFinset.image (decode n) :=
            mem_image_of_mem _ (List.mem_toFinset.mpr hu)
          have cap := linear _ member
          rw [← count_encode, encode_inter, encode_decode (bound u hu)] at cap
          exact cap
        have checked := pairs j.val (List.mem_range.mpr j.isLt) i.val (List.mem_range.mpr lt)
        rw [← eq] at checked
        simp only [Bool.or_eq_true,Bool.not_eq_true'] at checked
        exact checked.resolve_left (by rw [fit]; decide)
    obtain ⟨g,hg,hmem⟩ := List.any_eq_true.mp casted
    exact ⟨g,hg,List.contains_iff_mem.mp hmem⟩
  let c (A : Finset (Fin n)) : Fin n :=
    if h : eligible (blocks.toFinset.image (decode n)) A then
      ⟨groups.idxOf (Classical.choose (covered A h)),
        lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr (Classical.choose_spec (covered A h)).1) size⟩
    else ⟨0,hn⟩
  refine ⟨c,?_⟩
  intro A B hA hB ne meet
  simp only [c,dif_pos hA,dif_pos hB]
  intro heq
  have idx : groups.idxOf (Classical.choose (covered A hA)) = groups.idxOf (Classical.choose (covered B hB)) :=
    congrArg Fin.val heq
  have specA := Classical.choose_spec (covered A hA)
  have specB := Classical.choose_spec (covered B hB)
  have same : Classical.choose (covered A hA) = Classical.choose (covered B hB) := by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr specA.1),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr specB.1)]
    simp only [idx]
  have pair := clean _ specA.1 _ specA.2 _ (same ▸ specB.2)
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at pair
  exact pair.elim (fun h => ne (encode_injective h)) ((inter_nonzero_iff A B).mpr meet)

theorem color_of_reached {n : Nat} {ι : Type*} (states : ι → Finset (Finset (Fin n)))
    (colored : ∀ i, ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible (states i) A → eligible (states i) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B)
    (H : Finset (Finset (Fin n))) (size : ∀ A ∈ H, 2 ≤ A.card)
    (linear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (reached : ∃ (i : ι) (e : Fin n ≃ Fin n),
      states i = (H.filter (fun A => 3 ≤ A.card)).image (Finset.map e.toEmbedding)) :
    ∃ c : H → Fin n, ∀ A B : H, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨i,e,hi⟩ := reached
  obtain ⟨c,proper⟩ := colored i
  have included (A : H) : eligible (states i) (A.val.map e.toEmbedding) := by
    rw [hi]
    by_cases h : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨A.property,h⟩))
    · refine Or.inr ⟨?_,?_⟩
      · rw [Finset.card_map]
        have := size _ A.property
        omega
      · intro U hU
        obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hBH,hbig⟩ := Finset.mem_filter.mp hB
        rw [← Finset.map_inter, Finset.card_map]
        exact linear _ A.property B hBH (fun he => h (he ▸ hbig))
  refine ⟨fun A => c (A.val.map e.toEmbedding), ?_⟩
  intro A B hne hmeet
  exact proper _ _ (included A) (included B)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h)))
    (by rw [← Finset.map_inter]; exact hmeet.map)








theorem pairMask_bit {i j v : ℕ} :
    (((1 <<< i) ||| (1 <<< j)).testBit v = true) ↔ v = i ∨ v = j := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul,
    Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h; rcases h with h|h <;> omega
  · intro h; rcases h with h|h <;> omega

theorem mod_add_cancel_left {n x y z : ℕ} (hy : y < n) (hz : z < n)
    (h : (x + y) % n = (x + z) % n) : y = z := by
  have hmod : x + y ≡ x + z [MOD n] := h
  have yz : y ≡ z [MOD n] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl x) hmod
  exact Nat.ModEq.eq_of_lt_of_lt yz hy hz

theorem mod_add_cancel_right {n x y z : ℕ} (hy : y < n) (hz : z < n)
    (h : (y + x) % n = (z + x) % n) : y = z := by
  have hmod : y + x ≡ z + x [MOD n] := h
  have yz : y ≡ z [MOD n] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl x) hmod
  exact Nat.ModEq.eq_of_lt_of_lt yz hy hz

theorem pairMasks_same_or_disjoint_mod {n i j x y : ℕ}
    (hij : i < j) (hjn : j < n) (hxy : x < y) (hyn : y < n)
    (hsum : (i + j) % n = (x + y) % n) :
    (1 <<< i) ||| (1 <<< j) = (1 <<< x) ||| (1 <<< y) ∨
    (((1 <<< i) ||| (1 <<< j)) &&& ((1 <<< x) ||| (1 <<< y))) = 0 := by
  by_cases hdis : (((1 <<< i) ||| (1 <<< j)) &&& ((1 <<< x) ||| (1 <<< y))) = 0
  · exact Or.inr hdis
  · left
    obtain ⟨v,hv⟩ := exists_testBit_of_ne_zero hdis
    rw [Nat.testBit_and, Bool.and_eq_true] at hv
    have hv1 := pairMask_bit.mp hv.1
    have hv2 := pairMask_bit.mp hv.2
    have hin : i < n := by omega
    have hxn : x < n := by omega
    rcases hv1 with hvi | hvj <;> rcases hv2 with hvx | hvy
    · subst v; subst x
      have hyq : j = y := mod_add_cancel_left hjn hyn hsum
      subst y
      rfl
    · subst v; subst y
      have hsum' : (i + j) % n = (i + x) % n := by
        simpa [Nat.add_comm] using hsum
      have hq : j = x := mod_add_cancel_left hjn hxn hsum'
      omega
    · subst v; subst x
      have hsum' : (j + i) % n = (j + y) % n := by
        simpa [Nat.add_comm] using hsum
      have hq : i = y := mod_add_cancel_left hin hyn hsum'
      omega
    · subst v; subst y
      have hq : i = x := mod_add_cancel_right hin hxn hsum
      subst x
      rfl

theorem mod_inverse_endpoint {n c x y : ℕ} (hn : 0 < n) (hc : c < n) (hx : x < n) (hy : y < n)
    (h : (x + y) % n = c) :
    (c + n - x) % n = y := by
  let z := (c + n - x) % n
  have hzlt : z < n := Nat.mod_lt _ hn
  have hzmod : (x + z) % n = c := by
    by_cases hxle : x ≤ c
    · have hzval : z = c - x := by
        dsimp [z]
        have hrw : c + n - x = n + (c - x) := by
          rw [Nat.add_comm c n]
          exact Nat.add_sub_assoc hxle n
        rw [hrw, Nat.add_mod_left, Nat.mod_eq_of_lt]
        omega
      have hsum : x + z = c := by omega
      rw [hsum, Nat.mod_eq_of_lt hc]
    · have hxgt : c < x := by omega
      have hzval : z = c + n - x := by
        dsimp [z]
        apply Nat.mod_eq_of_lt
        omega
      have hsum : x + z = c + n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  have hjoin : (x + y) % n = (x + z) % n := by rw [h, hzmod]
  exact (mod_add_cancel_left hy hzlt hjoin).symm

theorem ovLookupMask_mem_nonnone {ov : List (ℕ × ℕ × ℕ)} {e : ℕ × ℕ × ℕ}
    (he : e ∈ ov) : ovLookupMask ov (ovMask e) ≠ none := by
  induction ov with
  | nil => contradiction
  | cons f fs ih =>
    simp only [ovLookupMask]
    rcases List.mem_cons.mp he with rfl | hf
    · simp
    · by_cases hm : ovMask f = ovMask e
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        exact ih hf

theorem zipIdx_mem_inj {α : Type} {xs : List α} {bp bq : α × ℕ}
    (hp : bp ∈ xs.zipIdx) (hq : bq ∈ xs.zipIdx) (h : bp.2 = bq.2) : bp = bq := by
  have hp' := List.mem_zipIdx hp
  have hq' := List.mem_zipIdx hq
  apply Prod.ext
  · rw [hp'.2.2, hq'.2.2]
    simp [h]
  · exact h

theorem mem_largeElems {a c packed : ℕ} {blocks : List ℕ} :
    a ∈ largeElems blocks packed c ↔
      ∃ bp ∈ blocks.zipIdx, bp.1 = a ∧ pos packed bp.2 = c := by
  simp [largeElems, List.mem_filterMap]

theorem mem_ovElems {a c : ℕ} {ov : List (ℕ × ℕ × ℕ)} :
    a ∈ ovElems ov c ↔ ∃ e ∈ ov, ovMask e = a ∧ e.2.2 = c := by
  simp [ovElems, List.mem_filterMap]

theorem mem_pairIndices {i j n : ℕ} :
    (i, j) ∈ pairIndices n ↔ i < j ∧ j < n := by
  simp only [pairIndices, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨j',hj,i',hi,h⟩
    cases h
    omega
  · intro h
    exact ⟨j,h.2,i,h.1,rfl⟩

theorem mem_modPairs {p c n : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)} :
    p ∈ modPairs n blocks ov c ↔
      ∃ i j, i < j ∧ j < n ∧ p = (1 <<< i) ||| (1 <<< j) ∧
        fits blocks p = true ∧ ovLookupMask ov p = none ∧ (i + j) % n = c := by
  constructor
  · intro hp
    simp only [modPairs, List.mem_filterMap] at hp
    obtain ⟨ij,hij,hout⟩ := hp
    by_cases hcond : (fits blocks ((1 <<< ij.1) ||| (1 <<< ij.2)) &&
      decide (ovLookupMask ov ((1 <<< ij.1) ||| (1 <<< ij.2)) = none) &&
      decide ((ij.1 + ij.2) % n = c)) = true
    · simp [hcond] at hout
      subst p
      obtain ⟨hijl,hjn⟩ := mem_pairIndices.mp hij
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨ij.1,ij.2,hijl,hjn,rfl,hcond.1.1,hcond.1.2,hcond.2⟩
    · simp [hcond] at hout
  · intro hp
    obtain ⟨i,j,hij,hjn,hp,hfit,hnone,hsum⟩ := hp
    simp only [modPairs, List.mem_filterMap]
    refine ⟨(i,j),mem_pairIndices.mpr ⟨hij,hjn⟩,?_⟩
    subst p
    have hcond : (fits blocks ((1 <<< i) ||| (1 <<< j)) &&
      decide (ovLookupMask ov ((1 <<< i) ||| (1 <<< j)) = none) &&
      decide ((i + j) % n = c)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hfit,hnone⟩,hsum⟩
    simp [hcond]

theorem mem_groupMod {a c n packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)} :
    a ∈ groupMod n blocks packed ov c ↔
      a ∈ largeElems blocks packed c ∨ a ∈ ovElems ov c ∨ a ∈ modPairs n blocks ov c := by
  simp [groupMod, List.mem_append]


theorem largeColorsCert_sound {n packed : ℕ} {blocks : List ℕ}
    (h : largeColorsCert n blocks packed = true) :
    ∀ bp ∈ blocks.zipIdx, pos packed bp.2 < n := by
  simp only [largeColorsCert, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem largeCert_sound {blocks : List ℕ} {packed : ℕ}
    (h : largeCert blocks packed = true) :
    ∀ bp ∈ blocks.zipIdx, ∀ bq ∈ blocks.zipIdx,
      bp.2 = bq.2 ∨ (bp.1 &&& bq.1) = 0 ∨ pos packed bp.2 ≠ pos packed bq.2 := by
  simp only [largeCert, allPairsBool, List.all_eq_true] at h
  intro bp hbp bq hbq
  have z := h bp hbp bq hbq
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at z
  tauto

theorem ovBasicCert_sound {n : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (h : ovBasicCert n blocks ov = true) :
    ∀ e ∈ ov, e.1 < e.2.1 ∧ e.2.1 < n ∧ e.2.2 < n ∧ fits blocks (ovMask e) = true := by
  simp only [ovBasicCert, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro e he
  have z := h e he
  tauto

theorem ovLargeCert_sound {packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (h : ovLargeCert blocks packed ov = true) :
    ∀ e ∈ ov, ∀ bp ∈ blocks.zipIdx,
      bp.1.testBit e.1 = true ∨ bp.1.testBit e.2.1 = true →
      pos packed bp.2 ≠ e.2.2 := by
  simp only [ovLargeCert, List.all_eq_true] at h
  intro e he bp hbp hor
  have z := h e he bp hbp
  have hb : (bp.1.testBit e.1 || bp.1.testBit e.2.1) = true := by
    simp only [Bool.or_eq_true]
    exact hor
  simp only [hb, ↓reduceIte, bne_iff_ne] at z
  exact z

theorem ovPairCert_sound {ov : List (ℕ × ℕ × ℕ)}
    (h : ovPairCert ov = true) :
    ∀ e ∈ ov, ∀ f ∈ ov,
      (ovMask e = ovMask f → e.2.2 = f.2.2) ∧
      (ovMask e ≠ ovMask f → ((ovMask e &&& ovMask f) = 0 ∨ e.2.2 ≠ f.2.2)) := by
  simp only [ovPairCert, allPairsBool, List.all_eq_true] at h
  intro e he f hf
  have z := h e he f hf
  by_cases hm : ovMask e = ovMask f
  · simp only [hm, ↓reduceIte, decide_eq_true_eq] at z
    exact ⟨fun _ => z, fun hne => False.elim (hne hm)⟩
  · simp only [hm, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at z
    exact ⟨fun heq => False.elim (hm heq), fun _ => by tauto⟩

theorem large_pair_same_color_disjoint {blocks : List ℕ} {packed c : ℕ}
    (hcert : largeCert blocks packed = true)
    {bp bq : ℕ × ℕ} (hp : bp ∈ blocks.zipIdx) (hq : bq ∈ blocks.zipIdx)
    (hcp : pos packed bp.2 = c) (hcq : pos packed bq.2 = c) :
    bp.1 = bq.1 ∨ (bp.1 &&& bq.1) = 0 := by
  have z := largeCert_sound hcert bp hp bq hq
  rcases z with hi | hd | hc
  · left
    have hpair := zipIdx_mem_inj hp hq hi
    cases hpair
    rfl
  · exact Or.inr hd
  · exfalso
    exact hc (hcp.trans hcq.symm)

theorem ov_pair_same_color_same_or_disjoint {ov : List (ℕ × ℕ × ℕ)} {c : ℕ}
    (hcert : ovPairCert ov = true)
    {e f : ℕ × ℕ × ℕ} (he : e ∈ ov) (hf : f ∈ ov)
    (hec : e.2.2 = c) (hfc : f.2.2 = c) :
    ovMask e = ovMask f ∨ (ovMask e &&& ovMask f) = 0 := by
  obtain ⟨hsame,hdiff⟩ := ovPairCert_sound hcert e he f hf
  by_cases hm : ovMask e = ovMask f
  · exact Or.inl hm
  · obtain hd | hc := hdiff hm
    · exact Or.inr hd
    · exfalso
      exact hc (hec.trans hfc.symm)

theorem large_ov_disjoint {blocks : List ℕ} {packed c : ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (hcert : ovLargeCert blocks packed ov = true)
    {bp : ℕ × ℕ} (hp : bp ∈ blocks.zipIdx) (hcp : pos packed bp.2 = c)
    {e : ℕ × ℕ × ℕ} (he : e ∈ ov) (hec : e.2.2 = c) :
    (bp.1 &&& ovMask e) = 0 := by
  by_contra hne
  obtain ⟨v,hv⟩ := exists_testBit_of_ne_zero hne
  rw [Nat.testBit_and, Bool.and_eq_true] at hv
  have hvov : v = e.1 ∨ v = e.2.1 := by
    have z := pairMask_bit.mp hv.2
    simpa [ovMask] using z
  have hbad := ovLargeCert_sound hcert e he bp hp (by
    rcases hvov with rfl | rfl
    · exact Or.inl hv.1
    · exact Or.inr hv.1)
  exact hbad (hcp.trans hec.symm)


theorem noLargeModCert_sound {n packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (h : noLargeModCert n blocks packed ov = true) :
    ∀ bp ∈ blocks.zipIdx, ∀ x < n,
      bp.1.testBit x = true →
      (pos packed bp.2 + n - x) % n ≠ x →
      fits blocks ((1 <<< x) ||| (1 <<< ((pos packed bp.2 + n - x) % n))) = true →
      ovLookupMask ov ((1 <<< x) ||| (1 <<< ((pos packed bp.2 + n - x) % n))) ≠ none := by
  simp only [noLargeModCert, List.all_eq_true, List.mem_range] at h
  intro bp hbp x hx hbit hze hfit
  have z := h bp hbp x hx
  simp only [Bool.or_eq_true, Bool.not_eq_true, Bool.eq_false_iff, decide_eq_true_eq] at z
  rcases z with z | ho
  · rcases z with z | hf
    · rcases z with hb | hz
      · simp [hbit] at hb
      · contradiction
    · simp [hfit] at hf
  · exact ho

theorem ovEndpointCert_sound {n c x y : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (h : ovEndpointCert n blocks ov x y c = true) :
    (c + n - x) % n ≠ x →
    (c + n - x) % n ≠ y →
    fits blocks ((1 <<< x) ||| (1 <<< ((c + n - x) % n))) = true →
    ovLookupMask ov ((1 <<< x) ||| (1 <<< ((c + n - x) % n))) ≠ none := by
  intro hzx hzy hfit
  simp only [ovEndpointCert, Bool.or_eq_true, Bool.not_eq_true, Bool.eq_false_iff,
    decide_eq_true_eq] at h
  rcases h with h | ho
  · rcases h with h | hf
    · rcases h with hz | hz
      · contradiction
      · contradiction
    · simp [hfit] at hf
  · exact ho

theorem noOvModCert_sound {n : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (h : noOvModCert n blocks ov = true) :
    ∀ e ∈ ov,
      ovEndpointCert n blocks ov e.1 e.2.1 e.2.2 = true ∧
      ovEndpointCert n blocks ov e.2.1 e.1 e.2.2 = true := by
  simp only [noOvModCert, List.all_eq_true, Bool.and_eq_true] at h
  exact h


theorem mod_pair_same_or_disjoint {n c i j x y : ℕ}
    (hij : i < j) (hjn : j < n) (hxy : x < y) (hyn : y < n)
    (hs1 : (i + j) % n = c) (hs2 : (x + y) % n = c) :
    (1 <<< i) ||| (1 <<< j) = (1 <<< x) ||| (1 <<< y) ∨
    (((1 <<< i) ||| (1 <<< j)) &&& ((1 <<< x) ||| (1 <<< y))) = 0 := by
  exact pairMasks_same_or_disjoint_mod hij hjn hxy hyn (hs1.trans hs2.symm)

theorem large_mod_disjoint {n c i j packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (hcn : c < n) (hcert : noLargeModCert n blocks packed ov = true)
    {bp : ℕ × ℕ} (hp : bp ∈ blocks.zipIdx) (hcp : pos packed bp.2 = c)
    (hij : i < j) (hjn : j < n)
    (hfit : fits blocks ((1 <<< i) ||| (1 <<< j)) = true)
    (hnone : ovLookupMask ov ((1 <<< i) ||| (1 <<< j)) = none)
    (hsum : (i + j) % n = c) :
    (bp.1 &&& ((1 <<< i) ||| (1 <<< j))) = 0 := by
  have hn : 0 < n := by omega
  have hin : i < n := by omega
  by_contra hne
  obtain ⟨v,hv⟩ := exists_testBit_of_ne_zero hne
  rw [Nat.testBit_and, Bool.and_eq_true] at hv
  have hvp : v = i ∨ v = j := pairMask_bit.mp hv.2
  rcases hvp with hvi | hvj
  · subst v
    have hz : (c + n - i) % n = j :=
      mod_inverse_endpoint hn hcn hin hjn hsum
    have hneqi : (pos packed bp.2 + n - i) % n ≠ i := by
      rw [hcp, hz]
      omega
    have hfitz : fits blocks ((1 <<< i) ||| (1 <<< ((pos packed bp.2 + n - i) % n))) = true := by
      rw [hcp, hz]
      exact hfit
    have hbad := noLargeModCert_sound hcert bp hp i hin hv.1 hneqi hfitz
    have hnonez : ovLookupMask ov ((1 <<< i) ||| (1 <<< ((pos packed bp.2 + n - i) % n))) = none := by
      rw [hcp, hz]
      exact hnone
    exact hbad hnonez
  · subst v
    have hsum' : (j + i) % n = c := by
      simpa [Nat.add_comm] using hsum
    have hz : (c + n - j) % n = i :=
      mod_inverse_endpoint hn hcn hjn hin hsum'
    have hneqj : (pos packed bp.2 + n - j) % n ≠ j := by
      rw [hcp, hz]
      omega
    have hfitz : fits blocks ((1 <<< j) ||| (1 <<< ((pos packed bp.2 + n - j) % n))) = true := by
      rw [hcp, hz, Nat.or_comm]
      exact hfit
    have hbad := noLargeModCert_sound hcert bp hp j hjn hv.1 hneqj hfitz
    have hnonez : ovLookupMask ov ((1 <<< j) ||| (1 <<< ((pos packed bp.2 + n - j) % n))) = none := by
      rw [hcp, hz, Nat.or_comm]
      exact hnone
    exact hbad hnonez

theorem ov_mod_endpoint_false {n c a b w : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (hcn : c < n)
    (hep : ovEndpointCert n blocks ov a b c = true)
    (ha : a < n) (hw : w < n) (haw : a ≠ w)
    (hsum : (a + w) % n = c)
    (hfit : fits blocks ((1 <<< a) ||| (1 <<< w)) = true)
    (hnone : ovLookupMask ov ((1 <<< a) ||| (1 <<< w)) = none)
    (hself : ovLookupMask ov ((1 <<< a) ||| (1 <<< b)) ≠ none) : False := by
  have hn : 0 < n := by omega
  have hz : (c + n - a) % n = w :=
    mod_inverse_endpoint hn hcn ha hw hsum
  have hza : (c + n - a) % n ≠ a := by omega
  have hfitz : fits blocks ((1 <<< a) ||| (1 <<< ((c + n - a) % n))) = true := by
    rw [hz]
    exact hfit
  have hnonez : ovLookupMask ov ((1 <<< a) ||| (1 <<< ((c + n - a) % n))) = none := by
    rw [hz]
    exact hnone
  by_cases hzb : (c + n - a) % n = b
  · subst b
    exact hself hnonez
  · have hbad := ovEndpointCert_sound hep hza hzb hfitz
    exact hbad hnonez

theorem ov_mod_disjoint {n c i j : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (hcn : c < n) (hcert : noOvModCert n blocks ov = true)
    {e : ℕ × ℕ × ℕ} (he : e ∈ ov) (hec : e.2.2 = c)
    (hx : e.1 < n) (hy : e.2.1 < n)
    (hij : i < j) (hjn : j < n)
    (hfit : fits blocks ((1 <<< i) ||| (1 <<< j)) = true)
    (hnone : ovLookupMask ov ((1 <<< i) ||| (1 <<< j)) = none)
    (hsum : (i + j) % n = c) :
    (ovMask e &&& ((1 <<< i) ||| (1 <<< j))) = 0 := by
  have hin : i < n := by omega
  obtain ⟨hep1,hep2⟩ := noOvModCert_sound hcert e he
  rw [hec] at hep1 hep2
  have hself0 := ovLookupMask_mem_nonnone he
  have hselfxy : ovLookupMask ov ((1 <<< e.1) ||| (1 <<< e.2.1)) ≠ none := by
    simpa [ovMask] using hself0
  have hselfyx : ovLookupMask ov ((1 <<< e.2.1) ||| (1 <<< e.1)) ≠ none := by
    simpa [Nat.or_comm] using hselfxy
  by_contra hne
  obtain ⟨v,hv⟩ := exists_testBit_of_ne_zero hne
  rw [Nat.testBit_and, Bool.and_eq_true] at hv
  have hvov : v = e.1 ∨ v = e.2.1 := by
    have z := pairMask_bit.mp hv.1
    simpa [ovMask] using z
  have hvp : v = i ∨ v = j := pairMask_bit.mp hv.2
  rcases hvov with hvx | hvy <;> rcases hvp with hvi | hvj
  · have hxi : e.1 = i := hvx.symm.trans hvi
    have hne : e.1 ≠ j := by rw [hxi]; exact ne_of_lt hij
    have hfit1 : fits blocks ((1 <<< e.1) ||| (1 <<< j)) = true := by
      rw [← hxi] at hfit
      exact hfit
    have hnone1 : ovLookupMask ov ((1 <<< e.1) ||| (1 <<< j)) = none := by
      rw [← hxi] at hnone
      exact hnone
    have hsum1 : (e.1 + j) % n = c := by
      rw [← hxi] at hsum
      exact hsum
    exact ov_mod_endpoint_false hcn hep1 hx hjn hne hsum1 hfit1 hnone1 hselfxy
  · have hxj : e.1 = j := hvx.symm.trans hvj
    have hne : e.1 ≠ i := by rw [hxj]; exact (ne_of_lt hij).symm
    have hfitj : fits blocks ((1 <<< i) ||| (1 <<< e.1)) = true := by
      rw [← hxj] at hfit
      exact hfit
    have hnonej : ovLookupMask ov ((1 <<< i) ||| (1 <<< e.1)) = none := by
      rw [← hxj] at hnone
      exact hnone
    have hsumj : (i + e.1) % n = c := by
      rw [← hxj] at hsum
      exact hsum
    have hfit1 : fits blocks ((1 <<< e.1) ||| (1 <<< i)) = true := by
      simpa [Nat.or_comm] using hfitj
    have hnone1 : ovLookupMask ov ((1 <<< e.1) ||| (1 <<< i)) = none := by
      simpa [Nat.or_comm] using hnonej
    have hsum1 : (e.1 + i) % n = c := by
      simpa [Nat.add_comm] using hsumj
    exact ov_mod_endpoint_false hcn hep1 hx hin hne hsum1 hfit1 hnone1 hselfxy
  · have hyi : e.2.1 = i := hvy.symm.trans hvi
    have hne : e.2.1 ≠ j := by rw [hyi]; exact ne_of_lt hij
    have hfit1 : fits blocks ((1 <<< e.2.1) ||| (1 <<< j)) = true := by
      rw [← hyi] at hfit
      exact hfit
    have hnone1 : ovLookupMask ov ((1 <<< e.2.1) ||| (1 <<< j)) = none := by
      rw [← hyi] at hnone
      exact hnone
    have hsum1 : (e.2.1 + j) % n = c := by
      rw [← hyi] at hsum
      exact hsum
    exact ov_mod_endpoint_false hcn hep2 hy hjn hne hsum1 hfit1 hnone1 hselfyx
  · have hyj : e.2.1 = j := hvy.symm.trans hvj
    have hne : e.2.1 ≠ i := by rw [hyj]; exact (ne_of_lt hij).symm
    have hfitj : fits blocks ((1 <<< i) ||| (1 <<< e.2.1)) = true := by
      rw [← hyj] at hfit
      exact hfit
    have hnonej : ovLookupMask ov ((1 <<< i) ||| (1 <<< e.2.1)) = none := by
      rw [← hyj] at hnone
      exact hnone
    have hsumj : (i + e.2.1) % n = c := by
      rw [← hyj] at hsum
      exact hsum
    have hfit1 : fits blocks ((1 <<< e.2.1) ||| (1 <<< i)) = true := by
      simpa [Nat.or_comm] using hfitj
    have hnone1 : ovLookupMask ov ((1 <<< e.2.1) ||| (1 <<< i)) = none := by
      simpa [Nat.or_comm] using hnonej
    have hsum1 : (e.2.1 + i) % n = c := by
      simpa [Nat.add_comm] using hsumj
    exact ov_mod_endpoint_false hcn hep2 hy hin hne hsum1 hfit1 hnone1 hselfyx


theorem mem_groupsMod {g : List ℕ} {n packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)} :
    g ∈ groupsMod n blocks packed ov ↔
      ∃ c < n, g = groupMod n blocks packed ov c := by
  simp [groupsMod, List.mem_map, List.mem_range, eq_comm]

theorem mem_of_ovLookupMask_nonnone {ov : List (ℕ × ℕ × ℕ)} {m : ℕ}
    (h : ovLookupMask ov m ≠ none) :
    ∃ e ∈ ov, ovMask e = m := by
  induction ov with
  | nil => contradiction
  | cons f fs ih =>
    simp only [ovLookupMask] at h
    by_cases hm : ovMask f = m
    · exact ⟨f, List.mem_cons_self, hm⟩
    · simp only [hm, ↓reduceIte] at h
      obtain ⟨e,he,hm2⟩ := ih h
      exact ⟨e, List.mem_cons_of_mem f he, hm2⟩

theorem mem_zipIdx_of_mem {α : Type} {xs : List α} {x : α} (h : x ∈ xs) :
    ∃ bp ∈ xs.zipIdx, bp.1 = x := by
  rw [List.exists_mem_zipIdx']
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨i,hi,rfl⟩

theorem assigned_of_mem_group {a c n packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (hc : c < n) (hmem : a ∈ groupMod n blocks packed ov c) :
    (groupsMod n blocks packed ov).any (fun g => g.contains a) = true := by
  rw [List.any_eq_true]
  refine ⟨groupMod n blocks packed ov c, ?_, List.contains_iff_mem.mpr hmem⟩
  exact mem_groupsMod.mpr ⟨c,hc,rfl⟩

theorem powPair_eq_shift (i j : ℕ) :
    (2^i ||| 2^j) = ((1 <<< i) ||| (1 <<< j)) := by
  simp [Nat.shiftLeft_eq]

theorem groupMod_pairwise_clean {n c packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (hlargecert : largeCert blocks packed = true)
    (hovbasic : ovBasicCert n blocks ov = true)
    (hovlarge : ovLargeCert blocks packed ov = true)
    (hovpair : ovPairCert ov = true)
    (hnolm : noLargeModCert n blocks packed ov = true)
    (hnoovm : noOvModCert n blocks ov = true)
    (hcn : c < n) {a b : ℕ}
    (ha : a ∈ groupMod n blocks packed ov c)
    (hb : b ∈ groupMod n blocks packed ov c) :
    a = b ∨ (a &&& b) = 0 := by
  rw [mem_groupMod] at ha hb
  rcases ha with haL | haO | haM <;> rcases hb with hbL | hbO | hbM
  · obtain ⟨bp,hp,hae,hcp⟩ := mem_largeElems.mp haL
    obtain ⟨bq,hq,hbe,hcq⟩ := mem_largeElems.mp hbL
    subst a
    subst b
    exact large_pair_same_color_disjoint hlargecert hp hq hcp hcq
  · obtain ⟨bp,hp,hae,hcp⟩ := mem_largeElems.mp haL
    obtain ⟨e,he,hbe,hec⟩ := mem_ovElems.mp hbO
    subst a
    subst b
    exact Or.inr (large_ov_disjoint hovlarge hp hcp he hec)
  · obtain ⟨bp,hp,hae,hcp⟩ := mem_largeElems.mp haL
    obtain ⟨i,j,hij,hjn,hbe,hfit,hnone,hsum⟩ := mem_modPairs.mp hbM
    subst a
    subst b
    exact Or.inr (large_mod_disjoint hcn hnolm hp hcp hij hjn hfit hnone hsum)
  · obtain ⟨e,he,hae,hec⟩ := mem_ovElems.mp haO
    obtain ⟨bp,hp,hbe,hcp⟩ := mem_largeElems.mp hbL
    subst a
    subst b
    right
    rw [Nat.and_comm]
    exact large_ov_disjoint hovlarge hp hcp he hec
  · obtain ⟨e,he,hae,hec⟩ := mem_ovElems.mp haO
    obtain ⟨f,hf,hbe,hfc⟩ := mem_ovElems.mp hbO
    subst a
    subst b
    exact ov_pair_same_color_same_or_disjoint hovpair he hf hec hfc
  · obtain ⟨e,he,hae,hec⟩ := mem_ovElems.mp haO
    obtain ⟨i,j,hij,hjn,hbe,hfit,hnone,hsum⟩ := mem_modPairs.mp hbM
    subst a
    subst b
    have hbasic := ovBasicCert_sound hovbasic e he
    exact Or.inr (ov_mod_disjoint hcn hnoovm he hec (lt_trans hbasic.1 hbasic.2.1) hbasic.2.1 hij hjn hfit hnone hsum)
  · obtain ⟨i,j,hij,hjn,hae,hfit,hnone,hsum⟩ := mem_modPairs.mp haM
    obtain ⟨bp,hp,hbe,hcp⟩ := mem_largeElems.mp hbL
    subst a
    subst b
    right
    rw [Nat.and_comm]
    exact large_mod_disjoint hcn hnolm hp hcp hij hjn hfit hnone hsum
  · obtain ⟨i,j,hij,hjn,hae,hfit,hnone,hsum⟩ := mem_modPairs.mp haM
    obtain ⟨e,he,hbe,hec⟩ := mem_ovElems.mp hbO
    subst a
    subst b
    have hbasic := ovBasicCert_sound hovbasic e he
    right
    rw [Nat.and_comm]
    exact ov_mod_disjoint hcn hnoovm he hec (lt_trans hbasic.1 hbasic.2.1) hbasic.2.1 hij hjn hfit hnone hsum
  · obtain ⟨i,j,hij,hjn,hae,hfit,hnone,hsum⟩ := mem_modPairs.mp haM
    obtain ⟨x,y,hxy,hyn,hbe,hfit2,hnone2,hsum2⟩ := mem_modPairs.mp hbM
    subst a
    subst b
    exact mod_pair_same_or_disjoint hij hjn hxy hyn hsum hsum2


theorem list_all_cons {α : Type} (p : α → Bool) {x : α} {xs : List α}
    (hx : p x = true) (hxs : xs.all p = true) : (x :: xs).all p = true := by
  simp [hx, hxs]

theorem list_all_append {α : Type} (p : α → Bool) {xs ys : List α}
    (hx : xs.all p = true) (hy : ys.all p = true) : (xs ++ ys).all p = true := by
  simp [List.all_append, hx, hy]

theorem list_all_flatten {α : Type} (p : α → Bool) {xss : List (List α)}
    (h : xss.all (fun xs => xs.all p) = true) : xss.flatten.all p = true := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    simp [List.flatten, List.all_append, h.1, ih h.2]

theorem modCert_colorOK {n packed : ℕ} {blocks : List ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (h : modCertOK n blocks packed ov = true) :
    colorOK n blocks (groupsMod n blocks packed ov) = true := by
  simp only [modCertOK, Bool.and_eq_true] at h
  have hcol : largeColorsCert n blocks packed = true := by tauto
  have hlarge : largeCert blocks packed = true := by tauto
  have hbasic : ovBasicCert n blocks ov = true := by tauto
  have hovlarge : ovLargeCert blocks packed ov = true := by tauto
  have hovpair : ovPairCert ov = true := by tauto
  have hnolm : noLargeModCert n blocks packed ov = true := by tauto
  have hnoovm : noOvModCert n blocks ov = true := by tauto
  simp only [colorOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · simp [groupsMod]
  · intro g hg a ha b hb
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    obtain ⟨c,hc,rfl⟩ := mem_groupsMod.mp hg
    exact groupMod_pairwise_clean hlarge hbasic hovlarge hovpair hnolm hnoovm hc ha hb
  · intro u hu
    obtain ⟨bp,hbp,hbu⟩ := mem_zipIdx_of_mem hu
    have hc : pos packed bp.2 < n := largeColorsCert_sound hcol bp hbp
    have hmemlarge : u ∈ largeElems blocks packed (pos packed bp.2) :=
      mem_largeElems.mpr ⟨bp,hbp,hbu,rfl⟩
    have hmemg : u ∈ groupMod n blocks packed ov (pos packed bp.2) :=
      mem_groupMod.mpr (Or.inl hmemlarge)
    exact assigned_of_mem_group hc hmemg
  · intro j hj i hi
    have hjn : j < n := List.mem_range.mp hj
    have hij : i < j := List.mem_range.mp hi
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    by_cases hfitpow : fits blocks (2^i ||| 2^j) = true
    · right
      have hfit : fits blocks ((1 <<< i) ||| (1 <<< j)) = true := by
        rwa [powPair_eq_shift i j] at hfitpow
      by_cases hnone : ovLookupMask ov ((1 <<< i) ||| (1 <<< j)) = none
      · have hc : (i + j) % n < n := Nat.mod_lt _ (by omega)
        have hmemmod : ((1 <<< i) ||| (1 <<< j)) ∈ modPairs n blocks ov ((i + j) % n) :=
          mem_modPairs.mpr ⟨i,j,hij,hjn,rfl,hfit,hnone,rfl⟩
        have hmemg : ((1 <<< i) ||| (1 <<< j)) ∈ groupMod n blocks packed ov ((i + j) % n) :=
          mem_groupMod.mpr (Or.inr (Or.inr hmemmod))
        have hassigned := assigned_of_mem_group hc hmemg
        rw [powPair_eq_shift i j]
        exact hassigned
      · have hnonnone : ovLookupMask ov ((1 <<< i) ||| (1 <<< j)) ≠ none := hnone
        obtain ⟨e,he,hmask⟩ := mem_of_ovLookupMask_nonnone hnonnone
        have hbasic_e := ovBasicCert_sound hbasic e he
        have hc : e.2.2 < n := hbasic_e.2.2.1
        have hmemov0 : ovMask e ∈ ovElems ov e.2.2 :=
          mem_ovElems.mpr ⟨e,he,rfl,rfl⟩
        have hmemov : ((1 <<< i) ||| (1 <<< j)) ∈ ovElems ov e.2.2 := by
          rw [← hmask]
          exact hmemov0
        have hmemg : ((1 <<< i) ||| (1 <<< j)) ∈ groupMod n blocks packed ov e.2.2 :=
          mem_groupMod.mpr (Or.inr (Or.inl hmemov))
        have hassigned := assigned_of_mem_group hc hmemg
        rw [powPair_eq_shift i j]
        exact hassigned
    · left
      simp [hfitpow]

def mr (n : ℕ) (blocks : List ℕ) (packed : ℕ) (ov : List (ℕ × ℕ × ℕ)) : TRow :=
  ⟨blocks, [], ov, packed⟩

def tl : Tree := Tree.leaf
def tn (l : Tree) (v : TRow) (r : Tree) : Tree := Tree.node l v r


def rowT (n : ℕ) (row : TRow) : Bool :=
  row.blocks.all (· < (1 <<< n)) && decide (n ≤ 32) && modCertOK n row.blocks row.packed row.extensions

theorem coloredT {n : ℕ} (hn : 0 < n) {T : Tree}
    (hall : T.all (rowT n) = true) (i : InTree T) :
    ∃ c : Finset (Fin n) → Fin n, ∀ A B,
      eligible (tstate n i.val) A → eligible (tstate n i.val) B → A ≠ B →
      (A ∩ B).Nonempty → c A ≠ c B := by
  obtain ⟨row,k,hk⟩ := i
  have q := Tree.all_get hall hk
  simp only [rowT, Bool.and_eq_true] at q
  obtain ⟨⟨hb,hn32⟩,hc⟩ := q
  have hb2 : row.blocks.all (· < 2^n) = true := by
    simpa [bounded, Nat.shiftLeft_eq] using hb
  exact row_colored_groups hn row.blocks (groupsMod n row.blocks row.packed row.extensions) hb2
    (modCert_colorOK hc)

theorem atomic_color_exact4 {n M : ℕ} (pre : List ARow) (T : Tree)
    (row0 : ARow) (hrow0 : row0 ∈ pre) (hrow0empty : row0.blocks = [])
    (hn : 0 < n) (hM : 3 ≤ M)
    (chkpre : pre.all (atomicRowQ n M 3 pre T) = true)
    (chkT : T.all (rowT n) = true)
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlinear : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hlarge : (L.filter fun a => 3 ≤ a.card).card = 4)
    (hbL : b ∈ L) (hbM : b.card = M)
    (hbmax : ∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have reached := atomic_reach_exact4 pre T row0 hrow0 hrow0empty hM chkpre L b hlinear hlarge hbL hbM hbmax
  exact color_of_reached (fun d : InTree T => tstate n d.val)
    (coloredT hn chkT) L hsize hlinear reached

theorem atomic_color_exactK {n M : ℕ} (K : ℕ) (pre : List ARow) (T : Tree)
    (row0 : ARow) (hrow0 : row0 ∈ pre) (hrow0empty : row0.blocks = [])
    (hn : 0 < n) (hK : 2 ≤ K) (hM : 3 ≤ M)
    (chkpre : pre.all (atomicRowQ n M (K - 1) pre T) = true)
    (chkT : T.all (rowT n) = true)
    (L : Finset (Finset (Fin n))) (b : Finset (Fin n))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlinear : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hlarge : (L.filter fun a => 3 ≤ a.card).card = K)
    (hbL : b ∈ L) (hbM : b.card = M)
    (hbmax : ∀ a ∈ L, 3 ≤ a.card → a.card ≤ b.card) :
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  have reached := atomic_reach_exactK K pre T row0 hrow0 hrow0empty hK hM chkpre L b hlinear hlarge hbL hbM hbmax
  exact color_of_reached (fun d : InTree T => tstate n d.val)
    (coloredT hn chkT) L hsize hlinear reached

end E19AtomicMask

-- module E19m.MaskPermutationCore

open Finset E19Atomic

namespace E19AtomicMask

open Finset




theorem testBit_applyPosGo (w b j : ℕ) :
    ∀ (L : List ℕ) (acc : ℕ), (applyPosGo w b L acc).testBit j = true ↔
      acc.testBit j = true ∨ ∃ i ∈ L, b.testBit i = true ∧ pos w i = j := by
  intro L
  induction L with
  | nil => intro acc; simp [applyPosGo]
  | cons i is ih =>
    intro acc
    rw [applyPosGo, ih]
    by_cases hb : b.testBit i = true
    · simp only [hb, if_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨k, hk, hbk, hpk⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, Or.inl rfl, hb, h⟩
        · exact Or.inr ⟨k, Or.inr hk, hbk, hpk⟩
      · rintro (h | ⟨k, (rfl | hk), hbk, hpk⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hpk)
        · exact Or.inr ⟨k, hk, hbk, hpk⟩
    · simp only [hb, if_false, List.mem_cons]
      constructor
      · rintro (h | ⟨k, hk, hbk, hpk⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, Or.inr hk, hbk, hpk⟩
      · rintro (h | ⟨k, (rfl | hk), hbk, hpk⟩)
        · exact Or.inl h
        · exact absurd hbk hb
        · exact Or.inr ⟨k, hk, hbk, hpk⟩

theorem testBit_applyMaskPos (n w b j : ℕ) :
    (applyMaskPos n w b).testBit j = true ↔ ∃ i < n, b.testBit i = true ∧ pos w i = j := by
  rw [applyMaskPos, testBit_applyPosGo]
  simp [List.mem_range]



def posFun {n : ℕ} (hn : 0 < n) (w : ℕ) (i : Fin n) : Fin n :=
  if h : pos w i.val < n then ⟨pos w i.val, h⟩ else ⟨0, hn⟩

theorem permOK_spec {n w : ℕ} (h : permOK n w = true) :
    (∀ i < n, pos w i < n) ∧ (∀ i < n, ∀ j < n, pos w i = pos w j → i = j) := by
  simp only [permOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  refine ⟨fun i hi => (h i hi).1, fun i hi j hj hij => ?_⟩
  rcases (h i hi).2 j hj with e | e
  · exact e
  · exact absurd hij e

theorem posFun_val {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) (i : Fin n) :
    (posFun hn w i).val = pos w i.val := by
  simp [posFun, (permOK_spec h).1 i.val i.isLt]

theorem posFun_injective {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) :
    Function.Injective (posFun hn w) := by
  intro i j hij
  have := congrArg Fin.val hij
  rw [posFun_val hn h, posFun_val hn h] at this
  exact Fin.ext ((permOK_spec h).2 _ i.isLt _ j.isLt this)

noncomputable def posEquiv {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) : Fin n ≃ Fin n :=
  Equiv.ofBijective (posFun hn w) (Finite.injective_iff_bijective.mp (posFun_injective hn h))

end E19AtomicMask


-- module E19m.Bridge







open Finset E19Atomic

namespace E19AtomicMask

theorem decode_applyMaskPos {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) (b : ℕ) :
    decode n (applyMaskPos n w b) = (decode n b).map (posEquiv hn h).toEmbedding := by
  ext j
  simp only [decode, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding,
    testBit_applyMaskPos]
  constructor
  · rintro ⟨i, hi, hb, hp⟩
    refine ⟨⟨i, hi⟩, hb, Fin.ext ?_⟩
    show (posFun hn w ⟨i, hi⟩).val = j.val
    rw [posFun_val hn h]; exact hp
  · rintro ⟨i, hb, rfl⟩
    exact ⟨i.val, i.isLt, hb, (posFun_val hn h i).symm⟩



def Colored {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∃ c : Finset (Fin n) → Fin n, ∀ A B, eligible F A → eligible F B → A ≠ B →
    (A ∩ B).Nonempty → c A ≠ c B

theorem colored_of_image {n : ℕ} (e : Fin n ≃ Fin n) (F : Finset (Finset (Fin n)))
    (h : Colored (F.image (Finset.map e.toEmbedding))) : Colored F := by
  classical
  obtain ⟨c, hc⟩ := h
  have elig : ∀ A, eligible F A → eligible (F.image (Finset.map e.toEmbedding)) (A.map e.toEmbedding) := by
    intro A hA
    rcases hA with hA | ⟨h2, hlin⟩
    · exact Or.inl (mem_image_of_mem _ hA)
    · refine Or.inr ⟨by rw [card_map]; exact h2, ?_⟩
      intro U hU
      obtain ⟨U0, hU0, rfl⟩ := mem_image.mp hU
      rw [← map_inter, card_map]
      exact hlin U0 hU0
  refine ⟨fun A => c (A.map e.toEmbedding), ?_⟩
  intro A B hA hB hne hmeet
  exact hc _ _ (elig A hA) (elig B hB) (fun h => hne (map_injective _ h))
    (by rw [← map_inter]; exact hmeet.map)



theorem image_relabel {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) (blocks : List ℕ) :
    (blocks.map (applyMaskPos n w)).toFinset.image (decode n) =
      (blocks.toFinset.image (decode n)).image (Finset.map (posEquiv hn h).toEmbedding) := by
  classical
  ext A
  simp only [mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨decode n b, ⟨b, hb, rfl⟩, (decode_applyMaskPos hn h b).symm⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨applyMaskPos n w b, ⟨b, hb, rfl⟩, decode_applyMaskPos hn h b⟩

theorem termRow_sound {n w packed : ℕ} (hn : 0 < n) {blocks : List ℕ}
    (hrow : termRowOK n w blocks packed = true) :
    Colored (blocks.toFinset.image (decode n)) := by
  simp only [termRowOK, Bool.and_eq_true] at hrow
  obtain ⟨⟨⟨hp, _⟩, hb'⟩, hm⟩ := hrow
  have hc := row_colored_groups hn _ _ hb' (modCert_colorOK hm)
  rw [image_relabel hn hp] at hc
  exact colored_of_image _ _ hc


theorem termRow_sound_oracle {n w : ℕ} (hn : 0 < n) {blocks : List ℕ}
    (oracle : ℕ → List ℕ → Option ℕ)
    (h : (match oracle w blocks with
          | some packed => termRowOK n w blocks packed
          | none => false) = true) :
    Colored (blocks.toFinset.image (decode n)) := by
  cases ho : oracle w blocks with
  | none => rw [ho] at h; exact absurd h (by simp)
  | some packed => rw [ho] at h; exact termRow_sound hn h

end E19AtomicMask

-- module E19m.Sat













open Finset E19Atomic E19AtomicMask

namespace E19Sat

theorem shift_and_one (b i : ℕ) : ((b >>> i) &&& 1) = if b.testBit i then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ i) with h | h <;> simp [h]

theorem popc_eq_sum (b : ℕ) : popc b = ∑ i ∈ Finset.range 13, if b.testBit i then 1 else 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← shift_and_one, popc,
    Nat.shiftRight_zero, zero_add]

theorem card_decode (b : ℕ) : (decode 13 b).card = popc b := by
  have h : (decode 13 b).map Fin.valEmbedding = (Finset.range 13).filter (fun i => b.testBit i) := by
    ext i
    simp only [decode, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j.isLt, hj⟩
    · rintro ⟨hi, hb⟩; exact ⟨⟨i, hi⟩, hb, rfl⟩
  rw [← card_map, h, popc_eq_sum, Finset.card_eq_sum_ones, Finset.sum_filter]

def stateOf (core candL t : List ℕ) : Finset (Finset (Fin 13)) :=
  (blocksOf core candL t).toFinset.image (decode 13)

theorem satOK_append (core candL : List ℕ) (candC : List (ℕ × ℕ)) (perms : List ℕ)
    (mem : List ℕ → Bool) (a b : List (List ℕ × List (ℕ × List ℕ))) :
    satOK core candL candC perms mem (a ++ b) =
      (satOK core candL candC perms mem a && satOK core candL candC perms mem b) := by
  simp [satOK, List.all_append]



def costF (W : Finset (Finset (Fin 13))) : ℕ := ∑ U ∈ W, costof U.card

def Legal (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : Prop :=
  3 ≤ B.card ∧ B.card ≤ 5 ∧ (∀ U ∈ W, (B ∩ U).card ≤ 1) ∧ costF W + costof B.card ≤ 23

abbrev img (e : Fin 13 ≃ Fin 13) (W : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  W.image (Finset.map e.toEmbedding)

theorem costF_img (e : Fin 13 ≃ Fin 13) (W : Finset (Finset (Fin 13))) :
    costF (img e W) = costF W := by
  unfold costF img
  rw [sum_image (fun x _ y _ h => map_injective _ h)]
  simp [card_map]

theorem legal_img {e : Fin 13 ≃ Fin 13} {W : Finset (Finset (Fin 13))} {B : Finset (Fin 13)}
    (h : Legal W B) : Legal (img e W) (B.map e.toEmbedding) := by
  obtain ⟨h3, h5, hlin, hc⟩ := h
  refine ⟨by rw [card_map]; exact h3, by rw [card_map]; exact h5, ?_, ?_⟩
  · intro U hU
    obtain ⟨U0, hU0, rfl⟩ := mem_image.mp hU
    rw [← map_inter, card_map]; exact hlin U0 hU0
  · rw [costF_img, card_map]; exact hc



theorem dec_inj {bs : List ℕ} (hb : ∀ u ∈ bs, u < 8192) :
    Set.InjOn (decode 13) (bs.toFinset : Set ℕ) := by
  intro x hx y hy h
  have hx' : x < 2 ^ 13 := hb x (List.mem_toFinset.mp hx)
  have hy' : y < 2 ^ 13 := hb y (List.mem_toFinset.mp hy)
  rw [← encode_decode hx', ← encode_decode hy', h]

theorem costL_eq {bs : List ℕ} (hw : wfBlocks bs = true) :
    costL bs = costF (bs.toFinset.image (decode 13)) := by
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  obtain ⟨hb, hnd⟩ := hw
  unfold costF costL
  rw [sum_image (dec_inj hb)]
  simp only [card_decode]
  rw [List.sum_toFinset _ hnd]

theorem legalBits_of_legal {bs : List ℕ} (hw : wfBlocks bs = true) {B : Finset (Fin 13)}
    (h : Legal (bs.toFinset.image (decode 13)) B) : legalBits bs (encode B) = true := by
  obtain ⟨h3, h5, hlin, hc⟩ := h
  have hb : ∀ u ∈ bs, u < 8192 := by
    have := hw; simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact this.1
  have hp : popc (encode B) = B.card := by rw [← card_decode, decode_encode]
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, hp]
  refine ⟨⟨⟨⟨encode_lt B, h3⟩, h5⟩, ?_⟩, ?_⟩
  · intro u hu
    have hu' : u < 2 ^ 13 := hb u hu
    have hmem : decode 13 u ∈ bs.toFinset.image (decode 13) :=
      mem_image_of_mem _ (List.mem_toFinset.mpr hu)
    have hcap := hlin _ hmem
    have : clear (encode B &&& u) == 0 := by
      rw [clear_zero_test, ← encode_decode hu', ← encode_inter, count_encode, decide_eq_true_eq]
      exact hcap
    exact beq_iff_eq.mp this
  · rw [costL_eq hw]; exact hc

theorem costL_append (xs ys : List ℕ) : costL (xs ++ ys) = costL xs + costL ys := by
  simp [costL, List.map_append, List.sum_append]

theorem legalBits_core {core xs : List ℕ} {b : ℕ} (h : legalBits (core ++ xs) b = true) :
    legalBits core b = true := by
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_append, costL_append] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, _⟩⟩, h5⟩ := h
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, by omega⟩

theorem mem_candList {core : List ℕ} {b : ℕ} (h : legalBits core b = true) :
    b ∈ candList core := by
  have hb : b < 8192 := by
    simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hb, h⟩

theorem checkNode_sound {core candL perms : List ℕ} {mem : List ℕ → Bool} {bs ext : List ℕ}
    {cst : ℕ} : ∀ (cs : List (ℕ × ℕ)) (ws : List (ℕ × List ℕ)),
      checkNode core candL perms mem bs ext cst cs ws = true →
      ∀ bc ∈ cs, quickLegal ext cst bc = true →
        ∃ w, attemptOK core candL perms mem bs bc.1 w = true := by
  intro cs
  induction cs with
  | nil => intro _ _ b hb; simp at hb
  | cons c cs ih =>
    intro ws h b hb hl
    unfold checkNode at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [if_pos hl] at h
      cases ws with
      | nil => exact absurd h (by simp)
      | cons w ws' =>
        simp only [Bool.and_eq_true] at h
        exact ⟨w, h.1⟩
    · by_cases hc : quickLegal ext cst c = true
      · rw [if_pos hc] at h
        cases ws with
        | nil => exact absurd h (by simp)
        | cons w ws' =>
          simp only [Bool.and_eq_true] at h
          exact ih ws' h.2 b hb' hl
      · rw [if_neg hc] at h
        exact ih ws h b hb' hl

theorem quickLegal_of_legalBits {core ext : List ℕ} {b : ℕ}
    (h : legalBits (core ++ ext) b = true) :
    quickLegal ext (costL (core ++ ext)) (b, costof (popc b)) = true := by
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_append] at h
  simp only [quickLegal, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h.1.2.2, h.2⟩

theorem setEqL_toFinset {xs ys : List ℕ} (h : setEqL xs ys = true) : xs.toFinset = ys.toFinset := by
  simp only [setEqL, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  ext x; simp only [List.mem_toFinset]
  exact ⟨h.1 x, h.2 x⟩

theorem testBit_setBits : ∀ (xs : List ℕ) (x : ℕ), (setBits xs).testBit x = decide (x ∈ xs)
  | [], x => by simp [setBits]
  | b :: bs, x => by
    rw [setBits, Nat.testBit_or, testBit_setBits bs x, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : x = b
    · simp [h]
    · have h' : b ≠ x := fun e => h e.symm
      simp [h, h']

theorem setEqB_toFinset {xs ys : List ℕ} (h : setEqB xs ys = true) : xs.toFinset = ys.toFinset := by
  simp only [setEqB, Bool.and_eq_true, List.all_eq_true] at h
  ext x
  simp only [List.mem_toFinset]
  constructor
  · intro hx
    exact List.contains_iff_mem.mp (h.1 x hx)
  · intro hx
    exact List.contains_iff_mem.mp (h.2 x hx)



theorem sat_step {core candL : List ℕ} {candC : List (ℕ × ℕ)} {perms : List ℕ}
    {mem : List ℕ → Bool} {nodes : List (List ℕ × List (ℕ × List ℕ))}
    (hsat : satOK core candL candC perms mem nodes = true) (hc : candL = candList core)
    (hcc : candC = candCost candL) (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ ws, (t, ws) ∈ nodes)
    (t : List ℕ) (ht : mem t = true) (e : Fin 13 ≃ Fin 13)
    (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13))
    (hW : stateOf core candL t = img e W) (hL : Legal W B) :
    ∃ t', mem t' = true ∧ ∃ e' : Fin 13 ≃ Fin 13,
      stateOf core candL t' = img e' (insert B W) := by
  classical
  obtain ⟨ws, hws⟩ := hmem t ht
  have hnode := List.all_eq_true.mp hsat _ hws
  simp only [Bool.and_eq_true] at hnode
  obtain ⟨hwf, hchk⟩ := hnode
  set bs := blocksOf core candL t with hbs
  have hL1 : Legal (bs.toFinset.image (decode 13)) (B.map e.toEmbedding) := by
    have := legal_img (e := e) hL
    rw [← hW] at this; exact this
  have hlb := legalBits_of_legal hwf hL1
  have hin : encode (B.map e.toEmbedding) ∈ candL := by
    rw [hc]; exact mem_candList (legalBits_core hlb)
  have hinC : (encode (B.map e.toEmbedding), costof (popc (encode (B.map e.toEmbedding)))) ∈ candC := by
    rw [hcc]; exact List.mem_map.mpr ⟨_, hin, rfl⟩
  obtain ⟨⟨pid, t'⟩, hatt⟩ := checkNode_sound candC ws hchk _ hinC (quickLegal_of_legalBits hlb)
  simp only [attemptOK, Bool.and_eq_true, decide_eq_true_eq] at hatt
  obtain ⟨⟨hpid, hm'⟩, hse⟩ := hatt
  have hp : permOK 13 (perms.getD pid 0) = true := by
    rw [List.getD_eq_getElem _ _ hpid]
    exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
  set g := posEquiv (by decide : 0 < 13) hp with hg
  refine ⟨t', hm', e.trans g, ?_⟩
  have h1 : stateOf core candL t' =
      (((encode (B.map e.toEmbedding)) :: bs).toFinset.image (decode 13)).image
        (Finset.map g.toEmbedding) := by
    unfold stateOf
    rw [← setEqB_toFinset hse, image_relabel]
  rw [h1, List.toFinset_cons, image_insert, decode_encode]
  have h2 : bs.toFinset.image (decode 13) = img e W := hW
  rw [h2]
  ext X
  simp only [img, mem_image, mem_insert]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rcases hY with rfl | ⟨Z, hZ, rfl⟩
    · exact ⟨B, Or.inl rfl, by rw [Finset.map_map]; rfl⟩
    · exact ⟨Z, Or.inr hZ, by rw [Finset.map_map]; rfl⟩
  · rintro ⟨Z, hZ, rfl⟩
    rcases hZ with rfl | hZ
    · exact ⟨Z.map e.toEmbedding, Or.inl rfl, by rw [Finset.map_map]; rfl⟩
    · exact ⟨Z.map e.toEmbedding, Or.inr ⟨Z, hZ, rfl⟩, by rw [Finset.map_map]; rfl⟩

end E19Sat

-- module L3EndpointAdapters





namespace L3EndpointAdapters

open SizeInterMaximality SizeInterScanSemantics E19Sat

variable {V : Type} [DecidableEq V]



theorem filterIntersects_card_eq_interCount_add_one
    (H : Finset (Finset V)) {x : Finset V}
    (hx : x ∈ H) (hnonempty : x.Nonempty) :
    (H.filter fun b => Intersects b x).card = interCount H x + 1 := by
  classical
  have hcount : interCount H x = ((H.erase x).filter fun b => Intersects b x).card := by
    unfold interCount
    rw [Finset.sum_boole (fun m => m ≠ x ∧ Intersects m x) H]
    have hfs : H.filter (fun m => m ≠ x ∧ Intersects m x) =
        (H.erase x).filter fun m => Intersects m x := by
      ext m
      simp [Finset.mem_filter, Finset.mem_erase, and_comm, and_left_comm, and_assoc]
    rw [hfs]
    simp
  have hset : H.filter (fun b => Intersects b x) =
      insert x ((H.erase x).filter fun b => Intersects b x) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hb
      by_cases hbxy : b = x
      · exact Or.inl hbxy
      · exact Or.inr ⟨⟨hbxy, hb.1⟩, hb.2⟩
    · intro hb
      rcases hb with rfl | ⟨⟨hbne, hbH⟩, hbint⟩
      · exact ⟨hx, by simpa [Intersects] using hnonempty⟩
      · exact ⟨hbH, hbint⟩
  have hxnot : x ∉ (H.erase x).filter fun b => Intersects b x := by
    simp
  rw [hset, Finset.card_insert_of_notMem hxnot, ← hcount]



theorem maximalSI_iff_filterIntersects
    {H : Finset (Finset V)} {x : Finset V}
    (hx : x ∈ H) (hnonempty : ∀ a ∈ H, a.Nonempty) :
    ((∀ m ∈ H, m.card ≤ x.card) ∧
      (∀ m ∈ H, m.card = x.card →
        (H.filter fun b => Intersects b m).card ≤
          (H.filter fun b => Intersects b x).card)) ↔
    (∀ m ∈ H, m.card ≤ x.card) ∧
      (∀ m ∈ H, m.card = x.card → interCount H m ≤ interCount H x) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro m hm hcard
    have hz := h.2 m hm hcard
    rw [filterIntersects_card_eq_interCount_add_one H hm (hnonempty m hm),
      filterIntersects_card_eq_interCount_add_one H hx (hnonempty x hx)] at hz
    omega
  · intro h
    refine ⟨h.1, ?_⟩
    intro m hm hcard
    have hz := h.2 m hm hcard
    rw [filterIntersects_card_eq_interCount_add_one H hm (hnonempty m hm),
      filterIntersects_card_eq_interCount_add_one H hx (hnonempty x hx)]
    omega


theorem map_symm_map_eq_id (e : Fin 13 ≃ Fin 13) (x : Finset (Fin 13)) :
    (x.map e.toEmbedding).map e.symm.toEmbedding = x := by
  ext v
  simp

theorem img_symm_img_eq_id (e : Fin 13 ≃ Fin 13) (F : Finset (Finset (Fin 13))) :
    img e.symm (img e F) = F := by
  apply Finset.ext
  intro x
  simp only [img, Finset.mem_image]
  constructor
  · intro hx
    rcases hx with ⟨y, hy, hyx⟩
    rcases hy with ⟨z, hz, rfl⟩
    rw [map_symm_map_eq_id] at hyx
    rw [hyx] at hz
    exact hz
  · intro hx
    refine ⟨x.map e.toEmbedding, ⟨x, hx, rfl⟩, ?_⟩
    exact map_symm_map_eq_id e x

theorem eq_img_symm_of_eq_img {e : Fin 13 ≃ Fin 13}
    {child representative : Finset (Finset (Fin 13))}
    (h : representative = img e child) :
    child = img e.symm representative := by
  rw [h]
  exact (img_symm_img_eq_id e child).symm


end L3EndpointAdapters

-- module SizeInterNoOmission

namespace SizeInterNoOmission

variable {V : Type} [DecidableEq V]
open SizeInterMaximality







theorem all_valid_certified_of_stepClosed
    (Certified Valid : Finset (Finset V) → Prop)
    (hroot : Certified ∅)
    (hereditary : ∀ H x, x ∈ H → Valid H → Valid (H.erase x))
    (stepClosed : ∀ F x, Certified F → x ∉ F →
      Valid (insert x F) → MaximalSI (insert x F) x → Certified (insert x F)) :
    ∀ H, Valid H → Certified H := by
  suffices aux : ∀ n H, H.card ≤ n → Valid H → Certified H by
    intro H hv
    exact aux H.card H (Nat.le_refl _) hv
  intro n
  induction n with
  | zero =>
      intro H hcard hv
      have hceq : H.card = 0 := by omega
      have hempty : H = ∅ := Finset.card_eq_zero.mp hceq
      rw [hempty]
      exact hroot
  | succ n ih =>
      intro H hcard hv
      by_cases hn : H.Nonempty
      · obtain ⟨x, hxmax⟩ := exists_maximalSI H hn
        rcases hxmax with ⟨hxH, hsz, hcnt⟩
        let F := H.erase x
        have hxnotF : x ∉ F := by simp [F]
        have hvF : Valid F := hereditary H x hxH hv
        have hlt : F.card < H.card := Finset.card_erase_lt_of_mem hxH
        have hFle : F.card ≤ n := by omega
        have hcertF : Certified F := ih F hFle hvF
        have hinsert : insert x F = H := Finset.insert_erase hxH
        have hstep : Certified (insert x F) :=
          stepClosed F x hcertF hxnotF
            (by rw [hinsert]; exact hv)
            (by rw [hinsert]; exact ⟨hxH, hsz, hcnt⟩)
        rwa [hinsert] at hstep
      · have hempty : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
        rw [hempty]
        exact hroot


end SizeInterNoOmission

-- module PermutationNoOmission

namespace PermutationNoOmission

variable {V : Type} [DecidableEq V]
open SizeInterMaximality PermutationAction

def SameOrbit (F G : Finset (Finset V)) : Prop :=
  ∃ π : Equiv.Perm V, permFamily π F = G

def CertOrbit (Certified : Finset (Finset V) → Prop) (H : Finset (Finset V)) : Prop :=
  ∃ R, Certified R ∧ SameOrbit R H

theorem sameOrbit_refl (F : Finset (Finset V)) : SameOrbit F F := by
  refine ⟨1, ?_⟩
  exact permFamily_one F

theorem sameOrbit_symm {F G : Finset (Finset V)} :
    SameOrbit F G → SameOrbit G F := by
  intro h
  rcases h with ⟨π, hπ⟩
  refine ⟨π.symm, ?_⟩
  rw [← hπ]
  exact permFamily_symm_right π F

theorem sameOrbit_trans {F G H : Finset (Finset V)} :
    SameOrbit F G → SameOrbit G H → SameOrbit F H := by
  intro h1 h2
  rcases h1 with ⟨π, hπ⟩
  rcases h2 with ⟨σ, hσ⟩
  refine ⟨σ * π, ?_⟩
  rw [permFamily_comp, hπ, hσ]

theorem certOrbit_self (Certified : Finset (Finset V) → Prop) {H : Finset (Finset V)}
    (h : Certified H) : CertOrbit Certified H := by
  exact ⟨H, h, sameOrbit_refl H⟩




theorem certOrbit_of_referenceEdge
    (Certified : Finset (Finset V) → Prop)
    {child representative : Finset (Finset V)} (π : Equiv.Perm V)
    (hrep : Certified representative)
    (hmap : permFamily π child = representative) :
    CertOrbit Certified child := by
  refine ⟨representative, hrep, π.symm, ?_⟩
  rw [← hmap]
  exact permFamily_symm_right π child









theorem certOrbit_stepClosed
    (Certified Valid : Finset (Finset V) → Prop)
    (hvalidperm : ∀ π H, Valid H ↔ Valid (permFamily π H))
    (scanStep : ∀ R x, Certified R → x ∉ R →
      Valid (insert x R) → MaximalSI (insert x R) x →
      CertOrbit Certified (insert x R)) :
    ∀ F x, CertOrbit Certified F → x ∉ F →
      Valid (insert x F) → MaximalSI (insert x F) x →
      CertOrbit Certified (insert x F) := by
  intro F x hcF hxnot hv hxmax
  rcases hcF with ⟨R, hcertR, π, hperm⟩
  let x0 := permLine π.symm x
  have hxx : permLine π x0 = x := by
    exact permLine_symm_left π x
  have hx0not : x0 ∉ R := by
    intro hx0
    have hmem : permLine π x0 ∈ permFamily π R := Finset.mem_image_of_mem (permLine π) hx0
    rw [hxx, hperm] at hmem
    exact hxnot hmem
  have hinsertperm : permFamily π (insert x0 R) = insert x F := by
    rw [permFamily_insert, hxx, hperm]
  have hv0 : Valid (insert x0 R) := by
    have hp := hvalidperm π (insert x0 R)
    apply hp.mpr
    rwa [hinsertperm]
  have hmax0 : MaximalSI (insert x0 R) x0 := by
    have hp := maximalSI_permLine π (insert x0 R) x0
    apply hp.mpr
    rwa [hinsertperm, hxx]
  have hc0 := scanStep R x0 hcertR hx0not hv0 hmax0
  rcases hc0 with ⟨Q, hcertQ, σ, hσ⟩
  refine ⟨Q, hcertQ, π * σ, ?_⟩
  rw [permFamily_comp, hσ, hinsertperm]







theorem all_valid_certOrbit_of_scanStep
    (Certified Valid : Finset (Finset V) → Prop)
    (hroot : Certified ∅)
    (hvalidperm : ∀ π H, Valid H ↔ Valid (permFamily π H))
    (hereditary : ∀ H x, x ∈ H → Valid H → Valid (H.erase x))
    (scanStep : ∀ R x, Certified R → x ∉ R →
      Valid (insert x R) → MaximalSI (insert x R) x →
      CertOrbit Certified (insert x R)) :
    ∀ H, Valid H → CertOrbit Certified H := by
  have hrootOrbit : CertOrbit Certified ∅ := by
    refine ⟨∅, hroot, 1, ?_⟩
    exact permFamily_one ∅
  have hstep : ∀ F x, CertOrbit Certified F → x ∉ F →
      Valid (insert x F) → MaximalSI (insert x F) x →
      CertOrbit Certified (insert x F) :=
    certOrbit_stepClosed Certified Valid hvalidperm scanStep
  exact SizeInterNoOmission.all_valid_certified_of_stepClosed
    (CertOrbit Certified) Valid hrootOrbit hereditary hstep


end PermutationNoOmission

-- module OrbitClosureAdapter








namespace OrbitClosureAdapter

open PermutationAction PermutationNoOmission E19Sat

abbrev Fam13 := Finset (Finset (Fin 13))

theorem permLine_eq_map (π : Fin 13 ≃ Fin 13) (L : Finset (Fin 13)) :
    permLine π L = L.map π.toEmbedding := by
  unfold permLine
  rw [Finset.map_eq_image π.toEmbedding]
  rfl

theorem permFamily_eq_img (π : Fin 13 ≃ Fin 13) (F : Fam13) :
    permFamily π F = img π F := by
  unfold permFamily img
  congr 1
  funext L
  exact permLine_eq_map π L


def orbitClosure (C0 : Finset Fam13) : Finset Fam13 :=
  (Finset.univ : Finset (Fin 13 ≃ Fin 13)).biUnion fun π => C0.image (img π)

theorem mem_orbitClosure {C0 : Finset Fam13} {F : Fam13} :
    F ∈ orbitClosure C0 ↔ ∃ π : Fin 13 ≃ Fin 13, ∃ R ∈ C0, img π R = F := by
  unfold orbitClosure
  simp

theorem base_subset_orbitClosure (C0 : Finset Fam13) :
    C0 ⊆ orbitClosure C0 := by
  intro F hF
  rw [mem_orbitClosure]
  refine ⟨1, F, hF, ?_⟩
  rw [← permFamily_eq_img]
  exact permFamily_one F

theorem mem_orbitClosure_of_mem_base {C0 : Finset Fam13} {F : Fam13}
    (h : F ∈ C0) : F ∈ orbitClosure C0 :=
  base_subset_orbitClosure C0 h

theorem mem_orbitClosure_of_certOrbit {C0 : Finset Fam13} {F : Fam13}
    (h : CertOrbit (fun R => R ∈ C0) F) : F ∈ orbitClosure C0 := by
  rcases h with ⟨R, hR, π, hπ⟩
  rw [mem_orbitClosure]
  refine ⟨π, R, hR, ?_⟩
  rw [← permFamily_eq_img]
  exact hπ


end OrbitClosureAdapter

-- module L3ScanEndpointAdapter









namespace L3ScanEndpointAdapter

open BiglineFamilyBasic SizeInterMaximality
open L3EndpointAdapters OrbitClosureAdapter PermutationAction PermutationNoOmission

abbrev Fam13 := Finset (Finset (Fin 13))

theorem chooseCost_eq_lineCost (a : Finset (Fin 13)) :
    a.card.choose 2 - 1 = lineCost a := by
  unfold lineCost
  rw [Nat.choose_two_right]

theorem chooseCost_sum_eq_familyCost (F : Fam13) :
    (∑ a ∈ F, (a.card.choose 2 - 1)) = familyCost F := by
  unfold familyCost
  apply Finset.sum_congr rfl
  intro a ha
  exact chooseCost_eq_lineCost a

theorem validBigline_of_endpoint
    {F : Fam13}
    (hsize : ∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinear : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23) :
    ValidBigline F := by
  refine ⟨hsize, hlinear, ?_⟩
  rwa [chooseCost_sum_eq_familyCost] at hcost

theorem nonempty_of_size_lower {a : Finset (Fin 13)} (h : 3 ≤ a.card) : a.Nonempty := by
  rw [← Finset.card_pos]
  omega




theorem endpoint_scanClosure_of_representative
    (C0 : Finset Fam13)
    (scanStep : ∀ R x, R ∈ C0 → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit (fun Q => Q ∈ C0) (insert x R))
    {F : Fam13} {x : Finset (Fin 13)}
    (hF : F ∈ orbitClosure C0)
    (hxnot : x ∉ F)
    (hsize : ∀ a ∈ insert x F, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinear : ∀ a ∈ insert x F, ∀ b ∈ insert x F, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ insert x F, (a.card.choose 2 - 1)) ≤ 23)
    (hdom : ∀ m ∈ insert x F, m.card ≤ x.card)
    (htied : ∀ m ∈ insert x F, m.card = x.card →
      ((insert x F).filter fun b => (b ∩ m).Nonempty).card ≤
        ((insert x F).filter fun b => (b ∩ x).Nonempty).card) :
    ∃ F' ∈ orbitClosure C0, ∃ e : Fin 13 ≃ Fin 13,
      insert x F = F'.image (Finset.map e.toEmbedding) := by
  classical
  have hvalid : ValidBigline (insert x F) :=
    validBigline_of_endpoint hsize hlinear hcost
  have hmemx : x ∈ insert x F := Finset.mem_insert_self x F
  have hnonempty : ∀ a ∈ insert x F, a.Nonempty := by
    intro a ha
    exact nonempty_of_size_lower (hsize a ha).1
  have hmaxpair := (maximalSI_iff_filterIntersects hmemx hnonempty).mp ⟨hdom, htied⟩
  have hmax : MaximalSI (insert x F) x := ⟨hmemx, hmaxpair.1, hmaxpair.2⟩
  have hparentOrbit : CertOrbit (fun Q => Q ∈ C0) F := by
    rw [mem_orbitClosure] at hF
    rcases hF with ⟨π, R, hR, himg⟩
    refine ⟨R, hR, π, ?_⟩
    rw [permFamily_eq_img]
    exact himg
  have hstepAll := certOrbit_stepClosed (fun Q => Q ∈ C0) ValidBigline
    (by
      intro π H
      exact (validBigline_permFamily_iff π H).symm)
    scanStep
  have hchildOrbit := hstepAll F x hparentOrbit hxnot hvalid hmax
  have hchildmem := mem_orbitClosure_of_certOrbit hchildOrbit
  rw [mem_orbitClosure] at hchildmem
  rcases hchildmem with ⟨e, R, hR, himg⟩
  refine ⟨R, mem_orbitClosure_of_mem_base hR, e, ?_⟩
  exact himg.symm







theorem endpoint_scanClosure_of_labeled
    (C0 : Finset Fam13)
    (bucket : Fam13 → Prop)
    (scanStep : ∀ F x, CertOrbit (fun Q => Q ∈ C0) F → x ∉ F →
      ValidBigline (insert x F) → MaximalSI (insert x F) x → bucket F →
      CertOrbit (fun Q => Q ∈ C0) (insert x F))
    {F : Fam13} {x : Finset (Fin 13)}
    (hF : F ∈ orbitClosure C0)
    (hxnot : x ∉ F)
    (hsize : ∀ a ∈ insert x F, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinear : ∀ a ∈ insert x F, ∀ b ∈ insert x F, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ insert x F, (a.card.choose 2 - 1)) ≤ 23)
    (hdom : ∀ m ∈ insert x F, m.card ≤ x.card)
    (htied : ∀ m ∈ insert x F, m.card = x.card →
      ((insert x F).filter fun b => (b ∩ m).Nonempty).card ≤
        ((insert x F).filter fun b => (b ∩ x).Nonempty).card)
    (hbucket : bucket F) :
    ∃ F' ∈ orbitClosure C0, ∃ e : Fin 13 ≃ Fin 13,
      insert x F = F'.image (Finset.map e.toEmbedding) := by
  have hvalid : ValidBigline (insert x F) :=
    validBigline_of_endpoint hsize hlinear hcost
  have hmemx : x ∈ insert x F := Finset.mem_insert_self x F
  have hnonempty : ∀ a ∈ insert x F, a.Nonempty := by
    intro a ha
    exact nonempty_of_size_lower (hsize a ha).1
  have hmaxpair := (maximalSI_iff_filterIntersects hmemx hnonempty).mp ⟨hdom, htied⟩
  have hmax : MaximalSI (insert x F) x := ⟨hmemx, hmaxpair.1, hmaxpair.2⟩
  have hparentOrbit : CertOrbit (fun Q => Q ∈ C0) F := by
    rw [mem_orbitClosure] at hF
    rcases hF with ⟨π, R, hR, himg⟩
    refine ⟨R, hR, π, ?_⟩
    rw [permFamily_eq_img]
    exact himg
  have hchildOrbit := scanStep F x hparentOrbit hxnot hvalid hmax hbucket
  have hchildmem := mem_orbitClosure_of_certOrbit hchildOrbit
  rw [mem_orbitClosure] at hchildmem
  rcases hchildmem with ⟨e, R, hR, himg⟩
  refine ⟨R, mem_orbitClosure_of_mem_base hR, e, ?_⟩
  exact himg.symm




theorem endpoint_coverage_of_certCoverage
    (C0 : Finset Fam13)
    (bucket : Fam13 → Prop)
    (coverage : ∀ F : Fam13, ValidBigline F → bucket F →
      CertOrbit (fun Q => Q ∈ C0) F)
    {F : Fam13}
    (hsize : ∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinear : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23)
    (hbucket : bucket F) :
    F ∈ orbitClosure C0 := by
  exact mem_orbitClosure_of_certOrbit
    (coverage F (validBigline_of_endpoint hsize hlinear hcost) hbucket)








theorem scanStep_of_internal_and_terminalCoverage
    {C0 : Finset Fam13}
    (internalStep : ∀ R x, R ∈ C0 → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      familyCost (insert x R) ≤ 21 →
      CertOrbit (fun Q => Q ∈ C0) (insert x R))
    (terminalCoverage : ∀ H : Fam13, ValidBigline H → 22 ≤ familyCost H →
      CertOrbit (fun Q => Q ∈ C0) H) :
    ∀ R x, R ∈ C0 → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit (fun Q => Q ∈ C0) (insert x R) := by
  intro R x hR hxnot hvalid hmax
  have hcostle : familyCost (insert x R) ≤ 23 := hvalid.2.2
  by_cases hlow : familyCost (insert x R) ≤ 21
  · exact internalStep R x hR hxnot hvalid hmax hlow
  · have hhigh : 22 ≤ familyCost (insert x R) := by omega
    exact terminalCoverage (insert x R) hvalid hhigh






theorem endpoint_coverage_of_representative
    (C0 : Finset Fam13)
    (hroot : (∅ : Fam13) ∈ C0)
    (scanStep : ∀ R x, R ∈ C0 → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit (fun Q => Q ∈ C0) (insert x R))
    {F : Fam13}
    (hsize : ∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinear : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23) :
    F ∈ orbitClosure C0 := by
  have hvalid : ValidBigline F := validBigline_of_endpoint hsize hlinear hcost
  have hall := all_valid_certOrbit_of_scanStep (fun Q => Q ∈ C0) ValidBigline
    hroot
    (by
      intro π H
      exact (validBigline_permFamily_iff π H).symm)
    (by
      intro H x hx hv
      exact validBigline_erase H x hv)
    scanStep
  exact mem_orbitClosure_of_certOrbit (hall F hvalid)

theorem root_mem_orbitClosure {C0 : Finset Fam13}
    (hroot : (∅ : Fam13) ∈ C0) : (∅ : Fam13) ∈ orbitClosure C0 :=
  mem_orbitClosure_of_mem_base hroot






theorem endpoint_member_validity_orbitClosure
    {C0 : Finset Fam13}
    (hvalid0 : ∀ R ∈ C0, ValidBigline R)
    {F : Fam13} (hF : F ∈ orbitClosure C0) :
    (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
      (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23 := by
  rw [mem_orbitClosure] at hF
  rcases hF with ⟨π, R, hR, himg⟩
  have hvalidR := hvalid0 R hR
  have hvalidPerm : ValidBigline (permFamily π R) :=
    (validBigline_permFamily_iff π R).mpr hvalidR
  rw [permFamily_eq_img] at hvalidPerm
  rw [himg] at hvalidPerm
  rcases hvalidPerm with ⟨hsize, hlinear, hcost⟩
  refine ⟨hsize, hlinear, ?_⟩
  rwa [chooseCost_sum_eq_familyCost]


end L3ScanEndpointAdapter

-- module L3ColoringOrbitAdapter





namespace L3ColoringOrbitAdapter

open E19Sat L3EndpointAdapters OrbitClosureAdapter

abbrev Fam13 := Finset (Finset (Fin 13))

theorem map_map_symm_eq_id2 (e : Fin 13 ≃ Fin 13) (x : Finset (Fin 13)) :
    (x.map e.symm.toEmbedding).map e.toEmbedding = x := by
  have h := map_symm_map_eq_id e.symm x
  simpa using h



def implicitPairs (F : Fam13) : Finset (Finset (Fin 13)) :=
  (Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a


def colorObjects (F : Fam13) : Finset (Finset (Fin 13)) :=
  F ∪ implicitPairs F


def ProperColoring13 (F : Fam13) : Prop :=
  ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
    A ∈ colorObjects F →
    B ∈ colorObjects F →
    A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

theorem mem_implicitPairs_map_symm_iff (π : Fin 13 ≃ Fin 13)
    {R : Fam13} {A : Finset (Fin 13)} :
    A.map π.symm.toEmbedding ∈ implicitPairs R ↔
      A ∈ implicitPairs (img π R) := by
  constructor
  · intro h
    rw [implicitPairs, Finset.mem_filter, Finset.mem_powersetCard] at h
    rw [implicitPairs, Finset.mem_filter, Finset.mem_powersetCard]
    have hcard : A.card = 2 := by
      have hc := h.1.2
      rw [Finset.card_map] at hc
      exact hc
    refine ⟨⟨Finset.subset_univ A, hcard⟩, ?_⟩
    intro a ha hsub
    simp [img] at ha
    rcases ha with ⟨r, hr, rfl⟩
    have hm : A.map π.symm.toEmbedding ⊆ r := by
      have hm0 := (Finset.map_subset_map (f := π.symm.toEmbedding)
        (s₁ := A) (s₂ := r.map π.toEmbedding)).mpr hsub
      rw [map_symm_map_eq_id π r] at hm0
      exact hm0
    exact h.2 r hr hm
  · intro h
    rw [implicitPairs, Finset.mem_filter, Finset.mem_powersetCard] at h
    rw [implicitPairs, Finset.mem_filter, Finset.mem_powersetCard]
    have hcard : (A.map π.symm.toEmbedding).card = 2 := by
      rw [Finset.card_map]
      exact h.1.2
    refine ⟨⟨Finset.subset_univ _, hcard⟩, ?_⟩
    intro r hr hsub
    have hm : A ⊆ r.map π.toEmbedding := by
      have hm0 := (Finset.map_subset_map (f := π.toEmbedding)
        (s₁ := A.map π.symm.toEmbedding) (s₂ := r)).mpr hsub
      rw [map_map_symm_eq_id2 π A] at hm0
      exact hm0
    have hamem : r.map π.toEmbedding ∈ img π R := by
      unfold img
      rw [Finset.mem_image]
      exact ⟨r, hr, rfl⟩
    exact h.2 _ hamem hm

theorem mem_colorObjects_map_symm_iff (π : Fin 13 ≃ Fin 13)
    {R : Fam13} {A : Finset (Fin 13)} :
    A.map π.symm.toEmbedding ∈ colorObjects R ↔
      A ∈ colorObjects (img π R) := by
  unfold colorObjects
  simp only [Finset.mem_union]
  constructor
  · intro h
    rcases h with hbig | hpair
    · refine Or.inl ?_
      unfold img
      rw [Finset.mem_image]
      refine ⟨A.map π.symm.toEmbedding, hbig, ?_⟩
      exact map_map_symm_eq_id2 π A
    · exact Or.inr ((mem_implicitPairs_map_symm_iff π).mp hpair)
  · intro h
    rcases h with hbig | hpair
    · rw [Finset.mem_image] at hbig
      rcases hbig with ⟨r, hr, hrA⟩
      refine Or.inl ?_
      have hreq : A.map π.symm.toEmbedding = r := by
        rw [← hrA]
        exact map_symm_map_eq_id π r
      rw [hreq]
      exact hr
    · exact Or.inr ((mem_implicitPairs_map_symm_iff π).mpr hpair)


theorem properColoring13_img {R : Fam13} (π : Fin 13 ≃ Fin 13)
    (h : ProperColoring13 R) : ProperColoring13 (img π R) := by
  rcases h with ⟨c0, hc0⟩
  refine ⟨fun A => c0 (A.map π.symm.toEmbedding), ?_⟩
  intro A B hA hB hne hinter
  have hA0 : A.map π.symm.toEmbedding ∈ colorObjects R :=
    (mem_colorObjects_map_symm_iff π).mpr hA
  have hB0 : B.map π.symm.toEmbedding ∈ colorObjects R :=
    (mem_colorObjects_map_symm_iff π).mpr hB
  have hne0 : A.map π.symm.toEmbedding ≠ B.map π.symm.toEmbedding := by
    intro heq
    apply hne
    have hmap := congrArg (fun z => z.map π.toEmbedding) heq
    rw [map_map_symm_eq_id2 π A, map_map_symm_eq_id2 π B] at hmap
    exact hmap
  have hinter0 : (A.map π.symm.toEmbedding ∩ B.map π.symm.toEmbedding).Nonempty := by
    rw [← Finset.map_inter]
    exact hinter.map
  exact hc0 _ _ hA0 hB0 hne0 hinter0


theorem properColoring13_orbitClosure
    {C0 : Finset Fam13}
    (hcolor0 : ∀ R ∈ C0, ProperColoring13 R)
    {F : Fam13} (hF : F ∈ orbitClosure C0) :
    ProperColoring13 F := by
  rw [mem_orbitClosure] at hF
  rcases hF with ⟨π, R, hR, himg⟩
  rw [← himg]
  exact properColoring13_img π (hcolor0 R hR)



theorem card_img (e : Fin 13 ≃ Fin 13) (F : Fam13) :
    (img e F).card = F.card := by
  unfold img
  exact Finset.card_image_of_injective F (Finset.map_injective e.toEmbedding)

theorem card_biUnion_img (e : Fin 13 ≃ Fin 13) (F : Fam13) :
    ((img e F).biUnion id).card = (F.biUnion id).card := by
  have hset : (img e F).biUnion id = (F.biUnion id).map e.toEmbedding := by
    ext x
    simp only [img, Finset.mem_biUnion, Finset.mem_image, id, Finset.mem_map]
    constructor
    · rintro ⟨A, ⟨U, hU, rfl⟩, hx⟩
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact ⟨y, ⟨U, hU, hy⟩, rfl⟩
    · rintro ⟨y, ⟨U, hU, hy⟩, rfl⟩
      exact ⟨U.map e.toEmbedding, ⟨U, hU, rfl⟩, Finset.mem_map_of_mem _ hy⟩
  rw [hset, Finset.card_map]



theorem properColoring13_orbitClosure_of_dense
    {C0 : Finset Fam13}
    (hcolor0 : ∀ R ∈ C0, 6 ≤ R.card → R.card ≤ 11 →
      (R.biUnion id).card = 12 → ProperColoring13 R)
    {F : Fam13} (hF : F ∈ orbitClosure C0)
    (h6 : 6 ≤ F.card) (h11 : F.card ≤ 11)
    (hsupport : (F.biUnion id).card = 12) :
    ProperColoring13 F := by
  rw [mem_orbitClosure] at hF
  rcases hF with ⟨π, R, hR, himg⟩
  have hcardR : R.card = F.card := by
    rw [← himg, card_img]
  have hsuppR : (R.biUnion id).card = 12 := by
    have hs := congrArg Finset.card (congrArg (Finset.biUnion · id) himg)
    rw [card_biUnion_img] at hs
    omega
  have hR6 : 6 ≤ R.card := by omega
  have hR11 : R.card ≤ 11 := by omega
  rw [← himg]
  exact properColoring13_img π (hcolor0 R hR hR6 hR11 hsuppR)


end L3ColoringOrbitAdapter

-- module L3EndpointAssembly





namespace L3EndpointAssembly

open BiglineFamilyBasic SizeInterMaximality
open L3EndpointAdapters L3ScanEndpointAdapter L3ColoringOrbitAdapter
open PermutationNoOmission OrbitClosureAdapter

abbrev Fam13 := Finset (Finset (Fin 13))


def bucketCode (F : Fam13) : Nat :=
  ∑ a ∈ F, ∑ v ∈ a, 2 ^ v.val


def LeafEndpoint (LO HI : Nat) : Prop :=
  ∃ C : Finset (Finset (Finset (Fin 13))),
    (∅ : Finset (Finset (Fin 13))) ∈ C ∧
    (∀ F ∈ C, (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) ∧
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) ∧
      (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23) ∧
    (∀ F ∈ C, ∀ x : Finset (Fin 13), x ∉ F →
      (∀ a ∈ insert x F, 3 ≤ a.card ∧ a.card ≤ 5) →
      (∀ a ∈ insert x F, ∀ b ∈ insert x F, a ≠ b → (a ∩ b).card ≤ 1) →
      (∑ a ∈ insert x F, (a.card.choose 2 - 1)) ≤ 23 →
      (∀ m ∈ insert x F, m.card ≤ x.card) →
      (∀ m ∈ insert x F, m.card = x.card →
        ((insert x F).filter fun b => (b ∩ m).Nonempty).card ≤
        ((insert x F).filter fun b => (b ∩ x).Nonempty).card) →
      LO ≤ bucketCode F ∧ bucketCode F < HI →
      ∃ F' ∈ C, ∃ e : Fin 13 ≃ Fin 13,
        insert x F = F'.image (Finset.map e.toEmbedding)) ∧
    (∀ F ∈ C,
      (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) →
      (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23 →
      6 ≤ F.card → F.card ≤ 11 → (F.biUnion id).card = 12 →
      ∃ c : Finset (Fin 13) → Fin 13, ∀ A B : Finset (Fin 13),
        A ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
        B ∈ F ∪ ((Finset.univ.powersetCard 2).filter fun z => ∀ a ∈ F, ¬ z ⊆ a) →
        A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
    (∀ F : Finset (Finset (Fin 13)),
      (∀ a ∈ F, 3 ≤ a.card ∧ a.card ≤ 5) →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) →
      (∑ a ∈ F, (a.card.choose 2 - 1)) ≤ 23 →
      LO ≤ bucketCode F ∧ bucketCode F < HI →
      F ∈ C)





theorem leafEndpoint_of_representativeCatalog
    (LO HI : Nat)
    (C0 : Finset Fam13)
    (hroot : (∅ : Fam13) ∈ C0)
    (hvalid0 : ∀ R ∈ C0, ValidBigline R)
    (scanStep : ∀ R x, R ∈ C0 → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit (fun Q => Q ∈ C0) (insert x R))
    (hcolor0 : ∀ R ∈ C0, 6 ≤ R.card → R.card ≤ 11 →
      (R.biUnion id).card = 12 → ProperColoring13 R) :
    LeafEndpoint LO HI := by
  refine ⟨orbitClosure C0, root_mem_orbitClosure hroot, ?_, ?_, ?_, ?_⟩
  · intro F hF
    exact endpoint_member_validity_orbitClosure hvalid0 hF
  · intro F hF x hxnot hsize hlinear hcost hdom htied hbucket
    exact endpoint_scanClosure_of_representative C0 scanStep hF hxnot
      hsize hlinear hcost hdom htied
  · intro F hF _hsize _hlinear _hcost hc6 hc11 hsupport
    rcases properColoring13_orbitClosure_of_dense hcolor0 hF hc6 hc11 hsupport with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    intro A B hA hB hne hmeet
    apply hc A B
    · simpa [colorObjects, implicitPairs] using hA
    · simpa [colorObjects, implicitPairs] using hB
    · exact hne
    · exact hmeet
  · intro F hsize hlinear hcost hbucket
    exact endpoint_coverage_of_representative C0 hroot scanStep hsize hlinear hcost











theorem leafEndpoint_of_bucketWitnesses
    (LO HI : Nat)
    (C0 : Finset Fam13)
    (hroot : (∅ : Fam13) ∈ C0)
    (hvalid0 : ∀ R ∈ C0, ValidBigline R)
    (scanStep : ∀ F x, CertOrbit (fun Q => Q ∈ C0) F → x ∉ F →
      ValidBigline (insert x F) → MaximalSI (insert x F) x →
      LO ≤ bucketCode F → bucketCode F < HI →
      CertOrbit (fun Q => Q ∈ C0) (insert x F))
    (coverage : ∀ F : Fam13, ValidBigline F →
      LO ≤ bucketCode F → bucketCode F < HI →
      CertOrbit (fun Q => Q ∈ C0) F)
    (hcolor0 : ∀ R ∈ C0, 6 ≤ R.card → R.card ≤ 11 →
      (R.biUnion id).card = 12 → ProperColoring13 R) :
    LeafEndpoint LO HI := by
  refine ⟨orbitClosure C0, ?_, ?_, ?_, ?_, ?_⟩
  · exact root_mem_orbitClosure hroot
  · intro F hF
    exact endpoint_member_validity_orbitClosure hvalid0 hF
  · intro F hFC x hxnot hsize hlinear hcost hdom htied hbucket
    exact endpoint_scanClosure_of_labeled C0 (fun G => LO ≤ bucketCode G ∧ bucketCode G < HI)
      (fun G y hy hyn hv hm hb => scanStep G y hy hyn hv hm hb.1 hb.2)
      hFC hxnot hsize hlinear hcost hdom htied hbucket
  · intro F hF _hsize _hlinear _hcost hc6 hc11 hsupport
    rcases properColoring13_orbitClosure_of_dense hcolor0 hF hc6 hc11 hsupport with ⟨c, hc⟩
    exact ⟨c, hc⟩
  · intro F hsize hlinear hcost hbucket
    exact endpoint_coverage_of_certCoverage C0
      (fun G => LO ≤ bucketCode G ∧ bucketCode G < HI)
      (fun G hv hb => coverage G hv hb.1 hb.2)
      hsize hlinear hcost hbucket


end L3EndpointAssembly

-- module L3Bucket31Coverage

namespace L3Bucket31Coverage

open Finset
open BiglineFamilyBasic
open L3EndpointAssembly
open E19Atomic E19AtomicMask

abbrev Fam13 := Finset (Finset (Fin 13))

def incidenceAt (F : Fam13) (v : Fin 13) : Nat :=
  (F.filter fun a => v ∈ a).card

def vertexWeight (v : Fin 13) : Nat := 2 ^ v.val

theorem incidenceAt_weighted_eq_sum (F : Fam13) (v : Fin 13) :
    incidenceAt F v * vertexWeight v =
      ∑ a ∈ F, if v ∈ a then vertexWeight v else 0 := by
  unfold incidenceAt
  rw [Finset.card_filter]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : v ∈ a <;> simp [h]

theorem line_weight_eq_indicator_sum (a : Finset (Fin 13)) :
    (∑ v ∈ a, vertexWeight v) = ∑ v : Fin 13, if v ∈ a then vertexWeight v else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext v
  simp



theorem incidenceAt_eq_sum_indicator (F : Fam13) (v : Fin 13) :
    incidenceAt F v = ∑ a ∈ F, (if v ∈ a then 1 else 0) := by
  unfold incidenceAt
  rw [Finset.card_filter]

theorem line_card_eq_indicator_sum (a : Finset (Fin 13)) :
    a.card = ∑ v : Fin 13, (if v ∈ a then 1 else 0) := by
  rw [← Finset.card_filter]
  congr 1
  ext v
  simp

theorem incidence_sum_eq_line_card_sum (F : Fam13) :
    (∑ v : Fin 13, incidenceAt F v) = ∑ a ∈ F, a.card := by
  calc
    (∑ v : Fin 13, incidenceAt F v)
        = ∑ v : Fin 13, ∑ a ∈ F, (if v ∈ a then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro v hv
          exact incidenceAt_eq_sum_indicator F v
    _ = ∑ a ∈ F, ∑ v : Fin 13, (if v ∈ a then 1 else 0) := by
          exact Finset.sum_comm
    _ = ∑ a ∈ F, a.card := by
          apply Finset.sum_congr rfl
          intro a ha
          exact (line_card_eq_indicator_sum a).symm

theorem incidence_sum_eq_low_of_high_zero (F : Fam13)
    (hhigh : ∀ v : Fin 13, 5 ≤ v.val → incidenceAt F v = 0) :
    (∑ v : Fin 13, incidenceAt F v) =
      incidenceAt F ⟨0, by norm_num⟩ + incidenceAt F ⟨1, by norm_num⟩ +
        incidenceAt F ⟨2, by norm_num⟩ + incidenceAt F ⟨3, by norm_num⟩ +
        incidenceAt F ⟨4, by norm_num⟩ := by
  rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ]
  have h5 := hhigh ⟨5, by norm_num⟩ (by norm_num)
  have h6 := hhigh ⟨6, by norm_num⟩ (by norm_num)
  have h7 := hhigh ⟨7, by norm_num⟩ (by norm_num)
  have h8 := hhigh ⟨8, by norm_num⟩ (by norm_num)
  have h9 := hhigh ⟨9, by norm_num⟩ (by norm_num)
  have h10 := hhigh ⟨10, by norm_num⟩ (by norm_num)
  have h11 := hhigh ⟨11, by norm_num⟩ (by norm_num)
  have h12 := hhigh ⟨12, by norm_num⟩ (by norm_num)
  rw [h5,h6,h7,h8,h9,h10,h11,h12]
  simp

theorem line_card_sum_bounds (F : Fam13) (hsize : SizeRange F) :
    3 * F.card ≤ (∑ a ∈ F, a.card) ∧ (∑ a ∈ F, a.card) ≤ 5 * F.card := by
  constructor
  · calc
      3 * F.card = ∑ a ∈ F, 3 := by simp; omega
      _ ≤ ∑ a ∈ F, a.card := by
        apply Finset.sum_le_sum
        intro a ha
        exact (hsize a ha).1
  · calc
      (∑ a ∈ F, a.card) ≤ ∑ a ∈ F, 5 := by
        apply Finset.sum_le_sum
        intro a ha
        exact (hsize a ha).2
      _ = 5 * F.card := by simp; omega

theorem incidence_le_card (F : Fam13) (v : Fin 13) :
    incidenceAt F v ≤ F.card := by
  unfold incidenceAt
  exact Finset.card_filter_le F fun a => v ∈ a


theorem incidence_arithmetic_cases (m0 m1 m2 m3 m4 n : Nat)
    (hw : m0 + 2*m1 + 4*m2 + 8*m3 + 16*m4 = 31)
    (h0 : m0 ≤ n) (h1 : m1 ≤ n) (h2 : m2 ≤ n) (h3 : m3 ≤ n) (h4 : m4 ≤ n)
    (hn : 1 ≤ n) (b0 : m0 ≤ 31) (b1 : m1 ≤ 15) (b2 : m2 ≤ 7)
    (b3 : m3 ≤ 3) (b4 : m4 ≤ 1)
    (hlo : 3*n ≤ m0+m1+m2+m3+m4)
    (hhi : m0+m1+m2+m3+m4 ≤ 5*n) :
    (m0=1 ∧ m1=1 ∧ m2=1 ∧ m3=1 ∧ m4=1 ∧ n=1) ∨
    (m0=3 ∧ m1=2 ∧ m2=2 ∧ m3=2 ∧ m4=0 ∧ n=3) := by
  interval_cases m4 <;> interval_cases m3 <;> interval_cases m2 <;> omega

theorem incidence_eq_zero_of_weighted31 {F : Fam13} {v : Fin 13}
    (hsum : (∑ v : Fin 13, incidenceAt F v * vertexWeight v) = 31)
    (hv : 5 ≤ v.val) :
    incidenceAt F v = 0 := by
  by_contra hz
  have hpos : 0 < incidenceAt F v := Nat.pos_of_ne_zero hz
  have htermle : incidenceAt F v * vertexWeight v ≤
      ∑ v : Fin 13, incidenceAt F v * vertexWeight v := by
    exact Finset.single_le_sum (f := fun i => incidenceAt F i * vertexWeight i) (fun i hi => Nat.zero_le _) (Finset.mem_univ v)
  have hpow : 32 ≤ vertexWeight v := by
    unfold vertexWeight
    have hp := Nat.pow_le_pow_right (by omega : 0 < 2) hv
    norm_num at hp
    exact hp
  have hterm : 32 ≤ incidenceAt F v * vertexWeight v := by
    calc
      32 ≤ vertexWeight v := hpow
      _ = 1 * vertexWeight v := by omega
      _ ≤ incidenceAt F v * vertexWeight v := Nat.mul_le_mul_right _ hpos
  omega

theorem weighted_sum_eq_low_of_high_zero (F : Fam13)
    (hhigh : ∀ v : Fin 13, 5 ≤ v.val → incidenceAt F v = 0) :
    (∑ v : Fin 13, incidenceAt F v * vertexWeight v) =
      incidenceAt F ⟨0, by norm_num⟩ + 2 * incidenceAt F ⟨1, by norm_num⟩ +
        4 * incidenceAt F ⟨2, by norm_num⟩ + 8 * incidenceAt F ⟨3, by norm_num⟩ +
        16 * incidenceAt F ⟨4, by norm_num⟩ := by
  rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ, vertexWeight]
  have h5 := hhigh ⟨5, by norm_num⟩ (by norm_num)
  have h6 := hhigh ⟨6, by norm_num⟩ (by norm_num)
  have h7 := hhigh ⟨7, by norm_num⟩ (by norm_num)
  have h8 := hhigh ⟨8, by norm_num⟩ (by norm_num)
  have h9 := hhigh ⟨9, by norm_num⟩ (by norm_num)
  have h10 := hhigh ⟨10, by norm_num⟩ (by norm_num)
  have h11 := hhigh ⟨11, by norm_num⟩ (by norm_num)
  have h12 := hhigh ⟨12, by norm_num⟩ (by norm_num)
  rw [h5,h6,h7,h8,h9,h10,h11,h12]
  omega

theorem weighted_incidence_sum_eq_bucketCode (F : Fam13) :
    (∑ v : Fin 13, incidenceAt F v * vertexWeight v) = bucketCode F := by
  calc
    (∑ v : Fin 13, incidenceAt F v * vertexWeight v)
        = ∑ v : Fin 13, ∑ a ∈ F, if v ∈ a then vertexWeight v else 0 := by
          apply Finset.sum_congr rfl
          intro v hv
          exact incidenceAt_weighted_eq_sum F v
    _ = ∑ a ∈ F, ∑ v : Fin 13, if v ∈ a then vertexWeight v else 0 := by
          exact Finset.sum_comm
    _ = bucketCode F := by
          unfold bucketCode
          apply Finset.sum_congr rfl
          intro a ha
          exact (line_weight_eq_indicator_sum a).symm

theorem incidence_profile_classification (F : Fam13)
    (hsize : SizeRange F) (hbucket : bucketCode F = 31) :
    let m0 := incidenceAt F ⟨0, by norm_num⟩
    let m1 := incidenceAt F ⟨1, by norm_num⟩
    let m2 := incidenceAt F ⟨2, by norm_num⟩
    let m3 := incidenceAt F ⟨3, by norm_num⟩
    let m4 := incidenceAt F ⟨4, by norm_num⟩
    (m0=1 ∧ m1=1 ∧ m2=1 ∧ m3=1 ∧ m4=1 ∧ F.card=1) ∨
    (m0=3 ∧ m1=2 ∧ m2=2 ∧ m3=2 ∧ m4=0 ∧ F.card=3) := by
  let m0 := incidenceAt F ⟨0, by norm_num⟩
  let m1 := incidenceAt F ⟨1, by norm_num⟩
  let m2 := incidenceAt F ⟨2, by norm_num⟩
  let m3 := incidenceAt F ⟨3, by norm_num⟩
  let m4 := incidenceAt F ⟨4, by norm_num⟩
  have hwsum : (∑ v : Fin 13, incidenceAt F v * vertexWeight v) = 31 := by
    rw [weighted_incidence_sum_eq_bucketCode F]
    exact hbucket
  have hhigh : ∀ v : Fin 13, 5 ≤ v.val → incidenceAt F v = 0 := by
    intro v hv
    exact incidence_eq_zero_of_weighted31 hwsum hv
  have hw : m0 + 2*m1 + 4*m2 + 8*m3 + 16*m4 = 31 := by
    have h := weighted_sum_eq_low_of_high_zero F hhigh
    rw [hwsum] at h
    simpa [m0,m1,m2,m3,m4] using h.symm
  have hsuminc : (∑ v : Fin 13, incidenceAt F v) = ∑ a ∈ F, a.card :=
    incidence_sum_eq_line_card_sum F
  have hlowsum : m0+m1+m2+m3+m4 = ∑ a ∈ F, a.card := by
    have h := incidence_sum_eq_low_of_high_zero F hhigh
    rw [hsuminc] at h
    simpa [m0,m1,m2,m3,m4] using h.symm
  have hbounds := line_card_sum_bounds F hsize
  have hlo : 3*F.card ≤ m0+m1+m2+m3+m4 := by
    rw [hlowsum]
    exact hbounds.1
  have hhi : m0+m1+m2+m3+m4 ≤ 5*F.card := by
    rw [hlowsum]
    exact hbounds.2
  have hn : 1 ≤ F.card := by
    by_contra hz
    have hc0 : F.card = 0 := by omega
    have hF : F = ∅ := Finset.card_eq_zero.mp hc0
    have hb0 : bucketCode F = 0 := by simp [hF, bucketCode]
    omega
  have h0 : m0 ≤ F.card := by simpa [m0] using incidence_le_card F ⟨0, by norm_num⟩
  have h1 : m1 ≤ F.card := by simpa [m1] using incidence_le_card F ⟨1, by norm_num⟩
  have h2 : m2 ≤ F.card := by simpa [m2] using incidence_le_card F ⟨2, by norm_num⟩
  have h3 : m3 ≤ F.card := by simpa [m3] using incidence_le_card F ⟨3, by norm_num⟩
  have h4 : m4 ≤ F.card := by simpa [m4] using incidence_le_card F ⟨4, by norm_num⟩
  have b0 : m0 ≤ 31 := by omega
  have b1 : m1 ≤ 15 := by omega
  have b2 : m2 ≤ 7 := by omega
  have b3 : m3 ≤ 3 := by omega
  have b4 : m4 ≤ 1 := by omega
  exact incidence_arithmetic_cases m0 m1 m2 m3 m4 F.card hw h0 h1 h2 h3 h4 hn b0 b1 b2 b3 b4 hlo hhi



def bucket31Line : Finset (Fin 13) :=
  Finset.univ.filter fun v => v.val < 5

def bucket31Family : Fam13 := {bucket31Line}

theorem mem_of_singleton_incidence_eq_one {L : Finset (Fin 13)} {v : Fin 13}
    (h : incidenceAt {L} v = 1) : v ∈ L := by
  by_contra hv
  have h0 : incidenceAt {L} v = 0 := by
    simp [incidenceAt, hv]
  omega

theorem notmem_of_singleton_incidence_eq_zero {L : Finset (Fin 13)} {v : Fin 13}
    (h : incidenceAt {L} v = 0) : v ∉ L := by
  by_contra hv
  have hfil : ({L} : Fam13).filter (fun a => v ∈ a) = {L} := by
    rw [Finset.filter_eq_self]
    intro x hx
    simp at hx
    subst x
    exact hv
  have h1 : incidenceAt {L} v = 1 := by
    simp [incidenceAt, hfil]
  omega

theorem incidence_nonzero_le_one_of_all_zero_mem (F : Fam13)
    (hlin : LinearFamily F)
    (hall0 : ∀ a ∈ F, (0 : Fin 13) ∈ a)
    {v : Fin 13} (hv : v ≠ 0) :
    incidenceAt F v ≤ 1 := by
  unfold incidenceAt
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hne
  have haF : a ∈ F := (Finset.mem_filter.mp ha).1
  have hbF : b ∈ F := (Finset.mem_filter.mp hb).1
  have hav : v ∈ a := (Finset.mem_filter.mp ha).2
  have hbv : v ∈ b := (Finset.mem_filter.mp hb).2
  have ha0 : (0 : Fin 13) ∈ a := hall0 a haF
  have hb0 : (0 : Fin 13) ∈ b := hall0 b hbF
  have hpair : ({0, v} : Finset (Fin 13)) ⊆ a ∩ b := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · simp [ha0, hb0]
    · simp [hav, hbv]
  have hcardpair : (({0, v} : Finset (Fin 13))).card = 2 := Finset.card_pair hv.symm
  have hlepair := Finset.card_le_card hpair
  have hlinab := hlin a haF b hbF hne
  omega

theorem eq_bucket31Family_of_profile_one (F : Fam13)
    (hhigh : ∀ v : Fin 13, 5 ≤ v.val → incidenceAt F v = 0)
    (h0 : incidenceAt F 0 = 1) (h1 : incidenceAt F 1 = 1)
    (h2 : incidenceAt F 2 = 1) (h3 : incidenceAt F 3 = 1)
    (h4 : incidenceAt F 4 = 1)
    (hc : F.card = 1) :
    F = bucket31Family := by
  rcases Finset.card_eq_one.mp hc with ⟨L, hL⟩
  subst F
  have hm0 : (0 : Fin 13) ∈ L := mem_of_singleton_incidence_eq_one h0
  have hm1 : (1 : Fin 13) ∈ L := mem_of_singleton_incidence_eq_one h1
  have hm2 : (2 : Fin 13) ∈ L := mem_of_singleton_incidence_eq_one h2
  have hm3 : (3 : Fin 13) ∈ L := mem_of_singleton_incidence_eq_one h3
  have hm4 : (4 : Fin 13) ∈ L := mem_of_singleton_incidence_eq_one h4
  have hn5 : (5 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 5 (by norm_num))
  have hn6 : (6 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 6 (by norm_num))
  have hn7 : (7 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 7 (by norm_num))
  have hn8 : (8 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 8 (by norm_num))
  have hn9 : (9 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 9 (by norm_num))
  have hn10 : (10 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 10 (by norm_num))
  have hn11 : (11 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 11 (by norm_num))
  have hn12 : (12 : Fin 13) ∉ L := notmem_of_singleton_incidence_eq_zero (hhigh 12 (by norm_num))
  congr 1
  ext v
  fin_cases v <;> simp [bucket31Line, hm0, hm1, hm2, hm3, hm4,
    hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12]

theorem false_of_profile_three (F : Fam13)
    (hlin : LinearFamily F)
    (h0 : incidenceAt F 0 = 3) (h1 : incidenceAt F 1 = 2)
    (hc : F.card = 3) : False := by
  have h0card : incidenceAt F 0 = F.card := by omega
  have hall0 : ∀ a ∈ F, (0 : Fin 13) ∈ a := by
    unfold incidenceAt at h0card
    exact Finset.card_filter_eq_iff.mp h0card
  have hle1 : incidenceAt F 1 ≤ 1 := by
    apply incidence_nonzero_le_one_of_all_zero_mem F hlin hall0
    norm_num
  omega



theorem bucket31_family_unique (F : Fam13)
    (hvalid : ValidBigline F) (hbucket : bucketCode F = 31) :
    F = bucket31Family := by
  have hclass := incidence_profile_classification F hvalid.1 hbucket
  rcases hclass with hcase | hcase
  · rcases hcase with ⟨h0, h1, h2, h3, h4, hc⟩
    have hwsum : (∑ v : Fin 13, incidenceAt F v * vertexWeight v) = 31 := by
      rw [weighted_incidence_sum_eq_bucketCode F]
      exact hbucket
    have hhigh : ∀ v : Fin 13, 5 ≤ v.val → incidenceAt F v = 0 := by
      intro v hv
      exact incidence_eq_zero_of_weighted31 hwsum hv
    exact eq_bucket31Family_of_profile_one F hhigh h0 h1 h2 h3 h4 hc
  · rcases hcase with ⟨h0, h1, h2, h3, h4, hc⟩
    exact False.elim (false_of_profile_three F hvalid.2.1 h0 h1 hc)

theorem bucket31Family_eq_parentRow31 :
    bucket31Family = ([31] : List Nat).toFinset.image (decode 13) := by
  decide +kernel



end L3Bucket31Coverage
theorem OMA.solution : OMA.R_toy_scan_bucket31_R1.H2 := by
  intro F hsize hlin hcost hbucket
  have hvalid : BiglineFamilyBasic.ValidBigline F :=
    L3ScanEndpointAdapter.validBigline_of_endpoint hsize hlin hcost
  have h := L3Bucket31Coverage.bucket31_family_unique F hvalid hbucket
  simpa [L3Bucket31Coverage.bucket31Family, L3Bucket31Coverage.bucket31Line] using h
