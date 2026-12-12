import FiniteH4SupportSplitIntegration
import HindmanSplitColoring

namespace HindmanSupport12Reduction

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter
open FiniteH4MasterIntegration
open HindmanSplitColoring

theorem exists_unique_not_mem_of_card12 (U : Finset (Fin 13)) (hU : U.card = 12) :
    ∃! v : Fin 13, v ∉ U := by
  classical
  have hcompcard : ((Finset.univ : Finset (Fin 13)) \ U).card = 1 := by
    rw [Finset.card_univ_sdiff U]
    simp [hU]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcompcard
  refine ⟨v, ?_, ?_⟩
  · have hvu : v ∈ (Finset.univ : Finset (Fin 13)) \ U := by rw [hv]; simp
    exact (Finset.mem_sdiff.mp hvu).2
  · intro y hy
    have hyu : y ∈ (Finset.univ : Finset (Fin 13)) \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
    rw [hv] at hyu
    exact Finset.mem_singleton.mp hyu

def supportNatPos (U : Finset (Fin 13)) (x : Fin 13) : ℕ :=
  if x ∈ U then (U.sort (· ≤ ·)).idxOf x + 1 else 13

theorem supportNatPos_mem_range {U : Finset (Fin 13)} {x : Fin 13} (hx : x ∈ U) :
    1 ≤ supportNatPos U x ∧ supportNatPos U x ≤ U.card := by
  rw [supportNatPos, if_pos hx]
  have hxl : x ∈ U.sort (· ≤ ·) := (Finset.mem_sort _).mpr hx
  have hlt := List.idxOf_lt_length_of_mem hxl
  have hlen : (U.sort (· ≤ ·)).length = U.card := Finset.length_sort (· ≤ ·)
  constructor
  · omega
  · rw [← hlen]
    omega

theorem supportNatPos_not_mem {U : Finset (Fin 13)} {x : Fin 13} (hx : x ∉ U) :
    supportNatPos U x = 13 := by
  rw [supportNatPos, if_neg hx]

theorem supportNatPos_injective (U : Finset (Fin 13)) (hU : U.card = 12) :
    Function.Injective (supportNatPos U) := by
  classical
  obtain ⟨v, hvout, hvuniq⟩ := exists_unique_not_mem_of_card12 U hU
  intro x y hxy
  unfold supportNatPos at hxy
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · rw [if_pos hx, if_pos hy] at hxy
    have hidx : (U.sort (· ≤ ·)).idxOf x = (U.sort (· ≤ ·)).idxOf y := by omega
    have hxl : x ∈ U.sort (· ≤ ·) := (Finset.mem_sort _).mpr hx
    exact (List.idxOf_inj hxl).mp hidx
  · rw [if_pos hx, if_neg hy] at hxy
    have hxr := supportNatPos_mem_range (U:=U) (x:=x) hx
    have hval : (U.sort (· ≤ ·)).idxOf x + 1 ≤ 12 := by
      have := hxr.2
      rw [hU] at this
      simpa [supportNatPos, if_pos hx] using this
    omega
  · rw [if_neg hx, if_pos hy] at hxy
    have hyr := supportNatPos_mem_range (U:=U) (x:=y) hy
    have hval : (U.sort (· ≤ ·)).idxOf y + 1 ≤ 12 := by
      have := hyr.2
      rw [hU] at this
      simpa [supportNatPos, if_pos hy] using this
    omega
  · rw [if_neg hx, if_neg hy] at hxy
    have hxv : x = v := hvuniq x hx
    have hyv : y = v := hvuniq y hy
    exact hxv.trans hyv.symm

def supportPosEmbedding (U : Finset (Fin 13)) (hU : U.card = 12) : Fin 13 ↪ ℕ :=
  ⟨supportNatPos U, supportNatPos_injective U hU⟩


theorem pair_eq_of_card_two {A : Finset (Fin 13)} {v x : Fin 13}
    (hcard : A.card = 2) (hv : v ∈ A) (hx : x ∈ A) (hxv : x ≠ v) :
    A = {v, x} := by
  classical
  have hsub : ({v, x} : Finset (Fin 13)) ⊆ A := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  have hp : ({v, x} : Finset (Fin 13)).card = 2 := Finset.card_pair (Ne.symm hxv)
  have hle : A.card ≤ ({v, x} : Finset (Fin 13)).card := by rw [hcard, hp]
  exact (Finset.eq_of_subset_of_card_le hsub hle).symm

theorem block_through_unique_outside_is_pair
    (L : Finset (Finset (Fin 13))) (U : Finset (Fin 13)) (v x : Fin 13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hvout : v ∉ U)
    (houtside_unique : ∀ y : Fin 13, y ∉ U → y = v)
    (hULarge : U = (largeBlocks L).biUnion id)
    {A : Finset (Fin 13)} (hA : A ∈ L) (hvA : v ∈ A) (hvx : x ≠ v) (hxA : x ∈ A) :
    x ∈ U ∧ A = {v, x} := by
  classical
  have hvnotlarge : ¬ 3 ≤ A.card := by
    intro h3
    have hAlarge : A ∈ largeBlocks L := Finset.mem_filter.mpr ⟨hA, h3⟩
    have hvU0 : v ∈ (largeBlocks L).biUnion id :=
      Finset.mem_biUnion.mpr ⟨A, hAlarge, hvA⟩
    have hvU : v ∈ U := by rwa [← hULarge] at hvU0
    exact hvout hvU
  have hcard2 : A.card = 2 := by
    have h2 := hsize A hA
    omega
  have hxU : x ∈ U := by
    by_contra hxout
    have hxvEq : x = v := houtside_unique x hxout
    exact hvx hxvEq
  exact ⟨hxU, pair_eq_of_card_two hcard2 hvA hxA hvx⟩


/-- Pointwise split predicate in the finite geometric support ordering. -/
def SupportSplit (U : Finset (Fin 13)) (A : Finset (Fin 13)) (c : ℕ) : Prop :=
  (∀ x ∈ A, c < supportNatPos U x) ∨ (∀ x ∈ A, supportNatPos U x ≤ c)

/-- A residual proper split coloring of the lines avoiding the unique missing support vertex. -/
def ResidualSplitColoring12 (L : Finset (Finset (Fin 13))) (U : Finset (Fin 13)) (v : Fin 13) : Prop :=
  ∃ f : Finset (Fin 13) → Fin 12,
    (∀ a ∈ L, v ∉ a → ∀ b ∈ L, v ∉ b → a ≠ b → (a ∩ b).Nonempty → f a ≠ f b) ∧
    ∀ a ∈ L, v ∉ a → SupportSplit U a (f a).val

/-- The exact finite endpoint remaining in the support-twelve Hindman lane. -/
def ResidualSplit12Endpoint : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    ExactH4Input L →
    ((largeBlocks L).biUnion id).card = 12 →
    ∃ v : Fin 13, v ∉ (largeBlocks L).biUnion id ∧
      ResidualSplitColoring12 L ((largeBlocks L).biUnion id) v

/-- Colors of star pairs are encoded by subtraction from the point sum, avoiding any
classical choice or pair-uniqueness inversion. -/
def starSumColor (n : ℕ) (B : Finset ℕ) : ℕ :=
  B.sum id - (n + 2)

theorem starSumColor_pair {n x : ℕ} (hxpos : 1 ≤ x) (hxn : x ≤ n) :
    starSumColor n ({x, n + 1} : Finset ℕ) = x - 1 := by
  have hne : x ≠ n + 1 := by omega
  rw [starSumColor, Finset.sum_pair hne]
  simp only [id_eq]
  omega

/-- Mapped finite family on the Hindman natural-number positions. -/
def natFamily (L : Finset (Finset (Fin 13))) (emb : Fin 13 ↪ ℕ) : Finset (Finset ℕ) :=
  L.image fun A => A.map emb

noncomputable def preimageColor (L : Finset (Finset (Fin 13))) (emb : Fin 13 ↪ ℕ)
    (f : Finset (Fin 13) → Fin 12) (B : Finset ℕ) : ℕ :=
  if h : ∃ A ∈ L, A.map emb = B then (f (Classical.choose h)).val else 0

theorem preimageColor_of_mem {L : Finset (Finset (Fin 13))} {emb : Fin 13 ↪ ℕ}
    {f : Finset (Fin 13) → Fin 12} {A : Finset (Fin 13)} (hA : A ∈ L) :
    preimageColor L emb f (A.map emb) = (f A).val := by
  classical
  unfold preimageColor
  let h : ∃ X ∈ L, X.map emb = A.map emb := ⟨A, hA, rfl⟩
  rw [dif_pos h]
  have hspec := Classical.choose_spec h
  have hEq : Classical.choose h = A :=
    Finset.map_injective emb (hspec.2)
  rw [hEq]



theorem supportPosEmbedding_apply (U : Finset (Fin 13)) (hU : U.card = 12) (x : Fin 13) :
    supportPosEmbedding U hU x = supportNatPos U x := rfl

theorem missing_pos_eq_13 {U : Finset (Fin 13)} {hU : U.card = 12} {v : Fin 13}
    (hvout : v ∉ U) :
    supportPosEmbedding U hU v = 13 := by
  exact supportNatPos_not_mem hvout

theorem not_mem_of_thirteen_not_mem_map {U : Finset (Fin 13)} {hU : U.card = 12}
    {v : Fin 13} (hvout : v ∉ U) {A : Finset (Fin 13)}
    (h13 : 13 ∉ A.map (supportPosEmbedding U hU)) :
    v ∉ A := by
  intro hvA
  have hm := Finset.mem_map.mpr ⟨v, hvA, missing_pos_eq_13 (hU:=hU) hvout⟩
  exact h13 hm

theorem natStarShape_of_mem
    (L : Finset (Finset (Fin 13))) (U : Finset (Fin 13)) (hU : U.card = 12) (v : Fin 13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hvout : v ∉ U)
    (houtside_unique : ∀ y : Fin 13, y ∉ U → y = v)
    (hULarge : U = (largeBlocks L).biUnion id)
    {B : Finset ℕ}
    (hB : B ∈ natFamily L (supportPosEmbedding U hU))
    (h13 : 13 ∈ B) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ 12 ∧ B = {x, 13} := by
  classical
  let emb := supportPosEmbedding U hU
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨z, hzA, hz13⟩ := Finset.mem_map.mp h13
  have hzv : z = v := by
    have hev : emb v = 13 := missing_pos_eq_13 (hU:=hU) hvout
    exact emb.injective (hz13.trans hev.symm)
  subst z
  have h2 := hsize A hA
  have hlt : 1 < A.card := by omega
  obtain ⟨x0, hx0A, hx0v⟩ := Finset.exists_mem_ne hlt v
  obtain ⟨hx0U, hp⟩ := block_through_unique_outside_is_pair L U v x0 hsize hvout
    houtside_unique hULarge hA hzA hx0v hx0A
  subst A
  let xp := emb x0
  have hxrange := supportNatPos_mem_range (U:=U) (x:=x0) hx0U
  have hxp_eq : xp = supportNatPos U x0 := rfl
  refine ⟨xp, ?_, ?_, ?_⟩
  · change 1 ≤ supportNatPos U x0
    exact hxrange.1
  · change supportNatPos U x0 ≤ 12
    have hle := hxrange.2
    rw [hU] at hle
    exact hle
  · have hev : emb v = 13 := missing_pos_eq_13 (hU:=hU) hvout
    rw [Finset.map_insert, Finset.map_singleton]
    change ({emb v, xp} : Finset ℕ) = ({xp, 13} : Finset ℕ)
    rw [hev]
    exact Finset.pair_comm 13 xp


theorem preimageColor_lt12 {L : Finset (Finset (Fin 13))} {emb : Fin 13 ↪ ℕ}
    {f : Finset (Fin 13) → Fin 12} {A : Finset (Fin 13)} (hA : A ∈ L) :
    preimageColor L emb f (A.map emb) < 12 := by
  rw [preimageColor_of_mem hA]
  exact (f A).isLt

theorem nat_residual_proper
    (L : Finset (Finset (Fin 13))) (U : Finset (Fin 13)) (hU : U.card = 12) (v : Fin 13)
    (hvout : v ∉ U) (f : Finset (Fin 13) → Fin 12)
    (hfprop : ∀ a ∈ L, v ∉ a → ∀ b ∈ L, v ∉ b → a ≠ b → (a ∩ b).Nonempty → f a ≠ f b) :
    ∀ a ∈ natFamily L (supportPosEmbedding U hU), 13 ∉ a →
      ∀ b ∈ natFamily L (supportPosEmbedding U hU), 13 ∉ b →
      a ≠ b → (a ∩ b).Nonempty →
      preimageColor L (supportPosEmbedding U hU) f a ≠
        preimageColor L (supportPosEmbedding U hU) f b := by
  classical
  let emb := supportPosEmbedding U hU
  intro an ha hn13a bn hb hn13b hne hmeet
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hb
  rw [preimageColor_of_mem hA, preimageColor_of_mem hB]
  have hvA : v ∉ A := not_mem_of_thirteen_not_mem_map (hU:=hU) hvout hn13a
  have hvB : v ∉ B := not_mem_of_thirteen_not_mem_map (hU:=hU) hvout hn13b
  have hneAB : A ≠ B := by
    intro hEq
    apply hne
    rw [hEq]
  obtain ⟨z, hz⟩ := hmeet
  have hzAmap : z ∈ A.map emb := (Finset.mem_inter.mp hz).1
  have hzBmap : z ∈ B.map emb := (Finset.mem_inter.mp hz).2
  obtain ⟨xA, hxA, hxAz⟩ := Finset.mem_map.mp hzAmap
  obtain ⟨xB, hxB, hxBz⟩ := Finset.mem_map.mp hzBmap
  have hxeq : xA = xB := emb.injective (hxAz.trans hxBz.symm)
  subst xB
  intro hval
  exact hfprop A hA hvA B hB hvB hneAB ⟨xA, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩ (Fin.ext hval)

theorem nat_residual_split
    (L : Finset (Finset (Fin 13))) (U : Finset (Fin 13)) (hU : U.card = 12) (v : Fin 13)
    (hvout : v ∉ U) (f : Finset (Fin 13) → Fin 12)
    (hfsplit : ∀ a ∈ L, v ∉ a → SupportSplit U a (f a).val) :
    ∀ a ∈ natFamily L (supportPosEmbedding U hU), 13 ∉ a →
      HindmanSplitColoring.Split a (preimageColor L (supportPosEmbedding U hU) f a) := by
  classical
  let emb := supportPosEmbedding U hU
  intro an ha hn13
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
  rw [preimageColor_of_mem hA]
  have hvA : v ∉ A := not_mem_of_thirteen_not_mem_map (hU:=hU) hvout hn13
  rcases hfsplit A hA hvA with hhigh | hlow
  · left
    intro y hy
    obtain ⟨x, hxA, hxy⟩ := Finset.mem_map.mp hy
    rw [← hxy]
    exact hhigh x hxA
  · right
    intro y hy
    obtain ⟨x, hxA, hxy⟩ := Finset.mem_map.mp hy
    rw [← hxy]
    exact hlow x hxA

theorem nat_points_le12
    (L : Finset (Finset (Fin 13))) (U : Finset (Fin 13)) (hU : U.card = 12) (v : Fin 13)
    (hvout : v ∉ U)
    (houtside_unique : ∀ y : Fin 13, y ∉ U → y = v) :
    ∀ a ∈ natFamily L (supportPosEmbedding U hU), 13 ∉ a →
      ∀ x ∈ a, x ≤ 12 := by
  classical
  let emb := supportPosEmbedding U hU
  intro an ha hn13 x hx
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨x0, hx0A, hx0x⟩ := Finset.mem_map.mp hx
  have hx0U : x0 ∈ U := by
    by_contra hxout
    have hx0v : x0 = v := houtside_unique x0 hxout
    subst x0
    have hv13 : emb v = 13 := missing_pos_eq_13 (hU:=hU) hvout
    have hmemb : emb v ∈ A.map emb := Finset.mem_map.mpr ⟨v, hx0A, rfl⟩
    exact hn13 (Eq.ndrec (motive := fun q => q ∈ A.map emb) hmemb hv13)
  have hr := supportNatPos_mem_range (U:=U) (x:=x0) hx0U
  rw [← hx0x]
  have hle := hr.2
  rw [hU] at hle
  exact hle


/-- Geometric support-twelve reduction to Hindman's abstract one-point extension theorem. -/
theorem color_of_residualSplit12
    (L : Finset (Finset (Fin 13))) (U : Finset (Fin 13)) (v : Fin 13)
    (hU : U.card = 12)
    (hULarge : U = (largeBlocks L).biUnion id)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hvout : v ∉ U)
    (houtside_unique : ∀ y : Fin 13, y ∉ U → y = v)
    (hres : ResidualSplitColoring12 L U v) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨f, hfprop, hfsplit⟩ := hres
  let emb : Fin 13 ↪ ℕ := supportPosEmbedding U hU
  let LN : Finset (Finset ℕ) := natFamily L emb
  have hstar : ∀ A ∈ LN, 12 + 1 ∈ A →
      ∃ x : ℕ, 1 ≤ x ∧ x ≤ 12 ∧ A = {x, 12 + 1} := by
    intro B hB h13
    exact natStarShape_of_mem L U hU v hsize hvout houtside_unique hULarge hB (by simpa using h13)
  have hcstar : ∀ x : ℕ, 1 ≤ x → x ≤ 12 →
      starSumColor 12 ({x, 12 + 1} : Finset ℕ) = x - 1 := by
    intro x hxpos hxn
    exact starSumColor_pair hxpos hxn
  have hpalette : ∀ A ∈ LN, 12 + 1 ∉ A →
      preimageColor L emb f A < 12 := by
    intro B hB _
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    exact preimageColor_lt12 hA
  have hproper0 : ∀ a ∈ LN, ∀ b ∈ LN, 12 + 1 ∉ a → 12 + 1 ∉ b →
      a ≠ b → (a ∩ b).Nonempty →
      preimageColor L emb f a ≠ preimageColor L emb f b := by
    intro a ha b hb hna hnb
    exact nat_residual_proper L U hU v hvout f hfprop a ha (by simpa using hna)
      b hb (by simpa using hnb)
  have hsplit0 : ∀ A ∈ LN, 12 + 1 ∉ A →
      HindmanSplitColoring.Split A (preimageColor L emb f A) := by
    intro B hB hnB
    exact nat_residual_split L U hU v hvout f hfsplit B hB (by simpa using hnB)
  have hpoints : ∀ A ∈ LN, 12 + 1 ∉ A → ∀ x ∈ A, x ≤ 12 := by
    intro B hB hnB
    exact nat_points_le12 L U hU v hvout houtside_unique B hB (by simpa using hnB)
  obtain ⟨cnat, hproperN, _hsplitN, hboundN⟩ :=
    HindmanSplitColoring.exists_hindman_onePointExtension LN 12
      (preimageColor L emb f) (starSumColor 12)
      hstar hcstar hpalette hproper0 hsplit0 hpoints
  have memLN (A : L) : A.1.map emb ∈ LN := by
    exact Finset.mem_image.mpr ⟨A.1, A.2, rfl⟩
  refine ⟨fun A => ⟨cnat (A.1.map emb), by
    have hb := hboundN _ (memLN A)
    omega⟩, ?_⟩
  intro A B hne hmeet heq
  have hneMap : A.1.map emb ≠ B.1.map emb := by
    intro hEq
    exact hne (Subtype.ext ((Finset.map_injective emb) hEq))
  obtain ⟨z, hz⟩ := hmeet
  have hzA : emb z ∈ A.1.map emb :=
    Finset.mem_map.mpr ⟨z, (Finset.mem_inter.mp hz).1, rfl⟩
  have hzB : emb z ∈ B.1.map emb :=
    Finset.mem_map.mpr ⟨z, (Finset.mem_inter.mp hz).2, rfl⟩
  have hmeetN : (A.1.map emb ∩ B.1.map emb).Nonempty :=
    ⟨emb z, Finset.mem_inter.mpr ⟨hzA, hzB⟩⟩
  exact hproperN _ (memLN A) _ (memLN B) hneMap hmeetN (congrArg Fin.val heq)

/-- The support-twelve Hindman endpoint follows from residual split colorings of the
twelve-point deletion spaces. -/
theorem hindmanSupport12Endpoint_of_residualSplit
    (hresEndpoint : ResidualSplit12Endpoint) :
    FiniteH4SupportSplitIntegration.HindmanSupport12Endpoint := by
  classical
  intro L hexact hsupport12
  let U : Finset (Fin 13) := (largeBlocks L).biUnion id
  have hU : U.card = 12 := hsupport12
  obtain ⟨v0, hv0out, hv0uniq⟩ := exists_unique_not_mem_of_card12 U hU
  obtain ⟨v, hvout, hres⟩ := hresEndpoint L hexact hsupport12
  have hvEq : v = v0 := hv0uniq v hvout
  subst v
  exact color_of_residualSplit12 L U v0 hU rfl hexact.hsize hv0out hv0uniq hres

#print axioms color_of_residualSplit12
#print axioms hindmanSupport12Endpoint_of_residualSplit

end HindmanSupport12Reduction
