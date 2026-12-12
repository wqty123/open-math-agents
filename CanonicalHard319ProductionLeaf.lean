import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finite.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.EquivFin

namespace E19AtomicMask

open Finset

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


theorem mem_zipIdx_of_mem {α : Type} {xs : List α} {x : α} (h : x ∈ xs) :
    ∃ bp ∈ xs.zipIdx, bp.1 = x := by
  rw [List.exists_mem_zipIdx']
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨i,hi,rfl⟩

end E19AtomicMask

/-!
Pure computational checker for Hindman split-colouring certificates.
This file deliberately imports nothing.
-/

namespace E19Split

def pos (w i : Nat) : Nat := (w >>> (5*i)) &&& 31

def permOK (n w : Nat) : Bool :=
  (List.range n).all fun i => pos w i < n &&
    (List.range n).all (fun j => i == j || pos w i != pos w j)

def bit (i : Nat) : Nat := 1 <<< i

def popc13 (b : Nat) : Nat :=
  (b &&& 1) + ((b >>> 1) &&& 1) + ((b >>> 2) &&& 1) + ((b >>> 3) &&& 1) + ((b >>> 4) &&& 1) +
  ((b >>> 5) &&& 1) + ((b >>> 6) &&& 1) + ((b >>> 7) &&& 1) + ((b >>> 8) &&& 1) +
  ((b >>> 9) &&& 1) + ((b >>> 10) &&& 1) + ((b >>> 11) &&& 1) + ((b >>> 12) &&& 1)

/-- Pairs in the same order as the certificate generator: `(0,1), (0,2), ..., (0,12), (1,2), ...`. -/
def pairIndicesX (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    (List.range' (i+1) (n-i-1)).map fun j => (i,j)

def pairMask (ij : Nat × Nat) : Nat := bit ij.1 ||| bit ij.2

def covers (b p : Nat) : Bool := decide ((p &&& b) = p)

def coverCount (blocks : List Nat) (p : Nat) : Nat :=
  (blocks.filter fun b => covers b p).length

def largeBasicOK (n : Nat) (blocks : List Nat) : Bool :=
  blocks.all fun b => decide (b < 2^n) && decide (3 ≤ popc13 b) && decide (popc13 b ≤ 5)

def largeLinearOK (blocks : List Nat) : Bool :=
  blocks.all fun a => blocks.all fun b =>
    decide (a = b) || decide (popc13 (a &&& b) ≤ 1)

/-- Implicit pair lines, in certificate order. -/
def implicitPairBlocks (n : Nat) (blocks : List Nat) : List Nat :=
  (pairIndicesX n).filterMap fun ij =>
    let p := pairMask ij
    if coverCount blocks p = 0 then some p else none

def pairCoverageOK (n : Nat) (blocks : List Nat) : Bool :=
  (pairIndicesX n).all fun ij => decide (coverCount blocks (pairMask ij) ≤ 1)

def completeBlocks (n : Nat) (blocks : List Nat) : List Nat :=
  blocks ++ implicitPairBlocks n blocks

def colorAt (packed i : Nat) : Nat := (packed >>> (4*i)) &&& 15

def minMaxPosGo (w : Nat) : List Nat → Nat → Nat → Nat × Nat
  | [], lo, hi => (lo, hi)
  | i :: is, lo, hi =>
    let p := pos w i + 1
    minMaxPosGo w is (min lo p) (max hi p)

def minMaxPos (n w b : Nat) : Nat × Nat :=
  minMaxPosGo w ((List.range n).filter fun i => b.testBit i) 100 0

def splitLineOK (n w b c : Nat) : Bool :=
  let mm := minMaxPos n w b
  decide (c < mm.1) || decide (mm.2 ≤ c)

def properColorsOK (blocks : List Nat) (packed : Nat) : Bool :=
  blocks.zipIdx.all fun ai =>
    blocks.zipIdx.all fun bj =>
      decide (ai.2 = bj.2) ||
        decide ((ai.1 &&& bj.1) = 0) ||
        decide (colorAt packed ai.2 != colorAt packed bj.2)

def splitColorsOK (n w : Nat) (blocks : List Nat) (packed : Nat) : Bool :=
  blocks.zipIdx.all fun bp =>
    decide (colorAt packed bp.2 < 13) && splitLineOK n w bp.1 (colorAt packed bp.2)

/-- Complete split-certificate checker.  `blocks` are only the large lines; pair lines are
reconstructed as the uncovered pairs in certificate order. -/
def splitRowOK (n w : Nat) (large : List Nat) (packedColors : Nat) : Bool :=
  permOK n w && largeBasicOK n large && largeLinearOK large && pairCoverageOK n large &&
    let bs := completeBlocks n large
    properColorsOK bs packedColors && splitColorsOK n w bs packedColors

def colorGroups (blocks : List Nat) (packed : Nat) : List (List Nat) :=
  (List.range 13).map fun c =>
    blocks.zipIdx.filterMap fun bp =>
      if colorAt packed bp.2 = c then some bp.1 else none

def disjointGroupsOK (groups : List (List Nat)) : Bool :=
  groups.all fun g =>
    g.all fun a => g.all fun b => decide (a = b) || decide ((a &&& b) = 0)

/-- Faster properness check: each colour class is explicitly disjoint.  Since every block
has exactly one stored colour, this is equivalent to pairwise properness. -/
def properColorsFastOK (blocks : List Nat) (packed : Nat) : Bool :=
  disjointGroupsOK (colorGroups blocks packed)

def splitRowFastOK (n w : Nat) (large : List Nat) (packedColors : Nat) : Bool :=
  permOK n w && largeBasicOK n large && largeLinearOK large && pairCoverageOK n large &&
    let bs := completeBlocks n large
    properColorsFastOK bs packedColors && splitColorsOK n w bs packedColors

def colorBoundOK (blocks : List Nat) (packed : Nat) : Bool :=
  blocks.zipIdx.all fun bp => decide (colorAt packed bp.2 < 13)

/-- Minimal terminal checker: stored colour classes are disjoint and every block has
one of the thirteen colours.  This is already a valid proper colouring of the decoded
block family; the split positions are only a search device and need not be kernel-checked. -/
def blocksBoundOK (n : Nat) (blocks : List Nat) : Bool :=
  blocks.all fun b => decide (b < 2^n)

def colorCertificateOK (n : Nat) (blocks : List Nat) (packed : Nat) : Bool :=
  blocksBoundOK n blocks && disjointGroupsOK (colorGroups blocks packed) && colorBoundOK blocks packed

/-- One-pass properness checker.  Bits `13*c .. 13*c+12` of the accumulator are the
union of all blocks already assigned colour `c`; bit 169 is an error flag. -/
def colorUnionStep (state b i packed : Nat) : Nat :=
  let c := colorAt packed i
  if c < 13 then
    let sh := 13*c
    let u := (state >>> sh) &&& 8191
    if (b &&& u) = 0 then state ||| (b <<< sh)
    else state ||| (1 <<< 169)
  else state ||| (1 <<< 169)

def colorUnionStateGo : List (Nat × Nat) → Nat → Nat → Nat
  | [], state, _ => state
  | bp :: rest, state, packed =>
    colorUnionStateGo rest (colorUnionStep state bp.1 bp.2 packed) packed

def colorUnionState (blocks : List Nat) (packed : Nat) : Nat :=
  colorUnionStateGo blocks.zipIdx 0 packed

def unionColorCertificateOK (n : Nat) (blocks : List Nat) (packed : Nat) : Bool :=
  blocksBoundOK n blocks && colorBoundOK blocks packed &&
    decide ((colorUnionState blocks packed).testBit 169 = false)


end E19Split


/-!
Soundness bridge for packed colour-certificate rows.  The Hindman permutation and
split inequalities are search devices only: once a complete list of block masks and
its thirteen colour classes are kernel-checked, the resulting proper colouring is
valid independently of how it was found.
-/

open Finset E19AtomicMask

namespace E19Split

theorem mem_colorGroups_of_mem {blocks : List Nat} {packed a : Nat}
    (ha : a ∈ blocks) (hc : ∀ bp ∈ blocks.zipIdx, colorAt packed bp.2 < 13) :
    ∃ g ∈ colorGroups blocks packed, a ∈ g := by
  obtain ⟨bp,hbp,hbe⟩ := mem_zipIdx_of_mem ha
  subst a
  let c := colorAt packed bp.2
  have hc13 : c < 13 := hc bp hbp
  have hm : bp.1 ∈ (blocks.zipIdx.filterMap fun bq =>
      if colorAt packed bq.2 = c then some bq.1 else none) := by
    rw [List.mem_filterMap]
    refine ⟨bp,hbp,?_⟩
    simp [c]
  refine ⟨blocks.zipIdx.filterMap (fun bq =>
      if colorAt packed bq.2 = c then some bq.1 else none), ?_, hm⟩
  rw [colorGroups,List.mem_map]
  exact ⟨c,List.mem_range.mpr hc13,rfl⟩

/-- A packed thirteen-colour certificate yields a proper colouring of the decoded
block family.  No pair-completion or split positional condition is needed here:
the certificate already contains every line whose colouring is being certified. -/
theorem colorCertificate_sound {blocks : List Nat} {packed : Nat}
    (hrow : colorCertificateOK 13 blocks packed = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ blocks.toFinset.image (decode 13) →
      B ∈ blocks.toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  simp only [colorCertificateOK,blocksBoundOK,colorBoundOK,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq] at hrow
  obtain ⟨⟨hbnd,hdisj0⟩,hcolor⟩ := hrow
  simp only [disjointGroupsOK,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hdisj0
  let groups := colorGroups blocks packed
  have hdisj : ∀ g ∈ groups, ∀ a ∈ g, ∀ b ∈ g, a = b ∨ (a &&& b) = 0 := by
    simpa [groups] using hdisj0
  have covered (A : Finset (Fin 13))
      (hA : A ∈ blocks.toFinset.image (decode 13)) :
      ∃ g ∈ groups, encode A ∈ g := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hA
    have huL : u ∈ blocks := List.mem_toFinset.mp hu
    have huB : u < 2^13 := hbnd u huL
    obtain ⟨g,hg,hmem⟩ := mem_colorGroups_of_mem huL hcolor
    rw [encode_decode huB]
    exact ⟨g,hg,hmem⟩
  let c (A : Finset (Fin 13)) : Fin 13 :=
    if h : A ∈ blocks.toFinset.image (decode 13) then
      ⟨groups.idxOf (Classical.choose (covered A h)),
        by
          have spec := Classical.choose_spec (covered A h)
          have hi := List.idxOf_lt_length_iff.mpr spec.1
          simpa [groups,colorGroups] using hi⟩
    else ⟨0,by omega⟩
  refine ⟨c,?_⟩
  intro A B hA hB hne hmeet
  simp only [c,dif_pos hA,dif_pos hB]
  intro heq
  have idx : groups.idxOf (Classical.choose (covered A hA)) =
      groups.idxOf (Classical.choose (covered B hB)) := congrArg Fin.val heq
  have specA := Classical.choose_spec (covered A hA)
  have specB := Classical.choose_spec (covered B hB)
  have same : Classical.choose (covered A hA) = Classical.choose (covered B hB) := by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr specA.1),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr specB.1)]
    simp only [idx]
  have z := hdisj _ specA.1 _ specA.2 _ (same ▸ specB.2)
  exact z.elim (fun hbit => hne (encode_injective hbit))
    (fun hdij => (inter_nonzero_iff A B).mpr hmeet hdij)

end E19Split


namespace E19Split

/-- Transport a checked canonical-row colouring to an actual large-block family.
`F` is the family of large lines; the canonical row stores only its large masks,
while the certificate colours their pair completion. -/
theorem color_of_certificate_transport {large : List Nat} {packed : Nat}
    (e : Fin 13 ≃ Fin 13) (F : Finset (Finset (Fin 13)))
    (hrow : colorCertificateOK 13 (completeBlocks 13 large) packed = true)
    (htrans : F = (large.toFinset.image (decode 13)).image
      (Finset.map e.toEmbedding)) :
    ∃ cl : F → Fin 13, ∀ A B : F, A ≠ B →
      (A.val ∩ B.val).Nonempty → cl A ≠ cl B := by
  classical
  obtain ⟨c0,hproper⟩ := colorCertificate_sound hrow
  have pre_mem {A : Finset (Fin 13)} (hA : A ∈ F) :
      A.map e.symm.toEmbedding ∈
        (completeBlocks 13 large).toFinset.image (decode 13) := by
    have him : A ∈ (large.toFinset.image (decode 13)).image
        (Finset.map e.toEmbedding) := by
      rwa [htrans] at hA
    obtain ⟨a0,ha0,rfl⟩ := mem_image.mp him
    have hback : (a0.map e.toEmbedding).map e.symm.toEmbedding = a0 := by
      ext x
      simp [Finset.mem_map]
    rw [hback]
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha0
    refine mem_image_of_mem _ ?_
    exact List.mem_toFinset.mpr
      (List.mem_append_left _ (List.mem_toFinset.mp hu))
  refine ⟨fun A => c0 (A.val.map e.symm.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hmeetpre : ((A.val.map e.symm.toEmbedding) ∩
      (B.val.map e.symm.toEmbedding)).Nonempty := by
    rw [← Finset.map_inter]
    exact hmeet.map
  exact hproper _ _ (pre_mem A.property) (pre_mem B.property)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h))) hmeetpre

end E19Split


namespace E19Split

/-- Transport a checked colouring certificate when the certificate's whole decoded
block family is exactly the target family up to a vertex permutation. -/
theorem color_of_certificate_blocks_transport {blocks : List Nat} {packed : Nat}
    (e : Fin 13 ≃ Fin 13) (F : Finset (Finset (Fin 13)))
    (hrow : colorCertificateOK 13 blocks packed = true)
    (htrans : F = (blocks.toFinset.image (decode 13)).image
      (Finset.map e.toEmbedding)) :
    ∃ cl : F → Fin 13, ∀ A B : F, A ≠ B →
      (A.val ∩ B.val).Nonempty → cl A ≠ cl B := by
  classical
  obtain ⟨c0,hproper⟩ := colorCertificate_sound hrow
  have pre_mem {A : Finset (Fin 13)} (hA : A ∈ F) :
      A.map e.symm.toEmbedding ∈ blocks.toFinset.image (decode 13) := by
    have him : A ∈ (blocks.toFinset.image (decode 13)).image
        (Finset.map e.toEmbedding) := by
      rwa [htrans] at hA
    obtain ⟨a0,ha0,rfl⟩ := mem_image.mp him
    have hback : (a0.map e.toEmbedding).map e.symm.toEmbedding = a0 := by
      ext x
      simp
    rwa [hback]
  refine ⟨fun A => c0 (A.val.map e.symm.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hmeetpre : ((A.val.map e.symm.toEmbedding) ∩
      (B.val.map e.symm.toEmbedding)).Nonempty := by
    rw [← Finset.map_inter]
    exact hmeet.map
  exact hproper _ _ (pre_mem A.property) (pre_mem B.property)
    (fun h => hne (Subtype.ext (Finset.map_injective _ h))) hmeetpre

end E19Split


namespace E19Split

open E19AtomicMask

theorem high_testBit_false {x n i : Nat} (h : x < 2^n) (hi : n ≤ i) :
    x.testBit i = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))

theorem shift_segment_testBit {b c d v : Nat} (hb : b < 8192) (hd : d < 13) (hv : v < 13) :
    ((b <<< (13*c)).testBit (13*d+v)) = decide (d = c ∧ b.testBit v) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hdc : d = c
  · subst d
    have hge : 13 * c + v ≥ 13 * c := by omega
    have hsub : 13 * c + v - 13 * c = v := by omega
    simp [hge,hsub]
  · have hb13 : b < 2^13 := hb
    by_cases hge : 13*d+v ≥ 13*c
    · have hk : 13 ≤ 13*d+v - 13*c := by omega
      have hbit : b.testBit (13*d+v - 13*c) = false :=
        high_testBit_false hb13 hk
      simp [hge,hbit,hdc]
    · simp [hge,hdc]

theorem segment_testBit (state c v : Nat) (hv : v < 13) :
    (((state >>> (13*c)) &&& 8191).testBit v) = state.testBit (13*c+v) := by
  rw [Nat.testBit_land, Nat.testBit_shiftRight]
  have hmask : (8191 : Nat).testBit v = true := by
    change ((2^13 : Nat) - 1).testBit v = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hv
  rw [hmask]
  simp [Nat.add_comm]

theorem exists_shared_bit_of_land_ne_zero {a b : Nat} (h : (a &&& b) ≠ 0) :
    ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  obtain ⟨i,hi,_⟩ := Nat.exists_most_significant_bit h
  rw [Nat.testBit_land, Bool.and_eq_true] at hi
  exact ⟨i,hi.1,hi.2⟩

theorem exists_shared13_of_land_ne_zero {a b : Nat} (ha : a < 8192) (h : (a &&& b) ≠ 0) :
    ∃ i, i < 13 ∧ a.testBit i = true ∧ b.testBit i = true := by
  obtain ⟨i,hae,hbe⟩ := exists_shared_bit_of_land_ne_zero h
  have hi : i < 13 := by
    by_contra hlt
    have h13 : 13 ≤ i := by omega
    have ha13 : a < 2^13 := ha
    rw [high_testBit_false ha13 h13] at hae
    contradiction
  exact ⟨i,hi,hae,hbe⟩

theorem error_bit_or_false_left {state x : Nat}
    (h : (state ||| x).testBit 169 = false) : state.testBit 169 = false := by
  rw [Nat.testBit_lor] at h
  simp at h
  exact h.1

def occupiedB (l : List (Nat × Nat)) (packed c v : Nat) : Bool :=
  l.any fun bp => decide (colorAt packed bp.2 = c) && bp.1.testBit v

def indexedDisjoint (l : List (Nat × Nat)) (packed : Nat) : Prop :=
  ∀ bp ∈ l, ∀ bq ∈ l, bp.2 ≠ bq.2 →
    colorAt packed bp.2 = colorAt packed bq.2 → (bp.1 &&& bq.1) = 0

def unionInv (l : List (Nat × Nat)) (state packed : Nat) : Prop :=
  state.testBit 169 = false →
    indexedDisjoint l packed ∧
    ∀ c v, c < 13 → v < 13 →
      state.testBit (13*c+v) = occupiedB l packed c v

theorem unionInv_nil : unionInv [] 0 packed := by
  intro _
  constructor
  · intro bp h
    cases h
  · intro c v hc hv
    simp [occupiedB]

theorem colorUnionStep_no_error_spec {state b i packed : Nat}
    (hc : colorAt packed i < 13)
    (hnoerr : (colorUnionStep state b i packed).testBit 169 = false) :
    state.testBit 169 = false ∧
      (b &&& ((state >>> (13 * colorAt packed i)) &&& 8191)) = 0 ∧
      colorUnionStep state b i packed =
        state ||| (b <<< (13 * colorAt packed i)) := by
  unfold colorUnionStep at hnoerr ⊢
  rw [if_pos hc] at hnoerr ⊢
  by_cases hover : (b &&& ((state >>> (13 * colorAt packed i)) &&& 8191)) = 0
  · rw [if_pos hover] at hnoerr ⊢
    exact ⟨error_bit_or_false_left hnoerr, hover, rfl⟩
  · rw [if_neg hover] at hnoerr
    rw [Nat.testBit_lor] at hnoerr
    have hbit : (1 <<< 169).testBit 169 = true := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      simp
    rw [hbit] at hnoerr
    simp at hnoerr

theorem updated_segment_testBit {pre : List (Nat × Nat)} {state b i packed d v : Nat}
    (hb : b < 8192) (hd : d < 13) (hv : v < 13)
    (hold : ∀ c, c < 13 → state.testBit (13*c+v) = occupiedB pre packed c v) :
    (state ||| (b <<< (13 * colorAt packed i))).testBit (13*d+v) =
      occupiedB (pre ++ [(b,i)]) packed d v := by
  rw [Nat.testBit_lor, shift_segment_testBit hb hd hv, hold d hd]
  have hsplit : occupiedB (pre ++ [(b,i)]) packed d v =
      (occupiedB pre packed d v ||
        (decide (colorAt packed i = d) && b.testBit v)) := by
    simp [occupiedB, List.any_append]
  rw [hsplit]
  by_cases hdc : d = colorAt packed i
  · subst d
    simp
  · have hdc' : colorAt packed i ≠ d := fun h => hdc h.symm
    simp [hdc, hdc']

theorem disjoint_current_of_no_overlap {pre : List (Nat × Nat)} {state b i packed : Nat}
    (hb : b < 8192)
    (hbits : ∀ v, v < 13 →
      state.testBit (13 * colorAt packed i + v) = occupiedB pre packed (colorAt packed i) v)
    (hover : (b &&& ((state >>> (13 * colorAt packed i)) &&& 8191)) = 0)
    {q : Nat × Nat} (hqmem : q ∈ pre)
    (hqcolor : colorAt packed q.2 = colorAt packed i) :
    (b &&& q.1) = 0 := by
  by_contra hne
  obtain ⟨v,hv,hbitb,hbitq⟩ := exists_shared13_of_land_ne_zero hb hne
  have hocc : occupiedB pre packed (colorAt packed i) v = true := by
    rw [occupiedB, List.any_eq_true]
    refine ⟨q,hqmem,?_⟩
    simp [hqcolor, hbitq]
  have hstate : state.testBit (13 * colorAt packed i + v) = true := by
    rw [hbits v hv]
    exact hocc
  have hu : ((state >>> (13 * colorAt packed i)) &&& 8191).testBit v = true := by
    rw [segment_testBit _ _ _ hv]
    exact hstate
  have hboth : (b &&& ((state >>> (13 * colorAt packed i)) &&& 8191)).testBit v = true := by
    rw [Nat.testBit_land, hbitb, hu]
    rfl
  rw [hover] at hboth
  simp at hboth

theorem indexedDisjoint_append_single {pre : List (Nat × Nat)} {x : Nat × Nat} {packed : Nat}
    (hprev : indexedDisjoint pre packed)
    (hnew : ∀ q ∈ pre, colorAt packed q.2 = colorAt packed x.2 →
      (x.1 &&& q.1) = 0) :
    indexedDisjoint (pre ++ [x]) packed := by
  intro bp hbp bq hbq hnei hcolor
  rw [List.mem_append] at hbp hbq
  rcases hbp with hbp | hbp
  · rcases hbq with hbq | hbq
    · exact hprev bp hbp bq hbq hnei hcolor
    · have hqeq : bq = x := by simpa using hbq
      subst bq
      have hx := hnew bp hbp hcolor
      rw [Nat.land_comm]
      exact hx
  · have hpeq : bp = x := by simpa using hbp
    subst bp
    rcases hbq with hbq | hbq
    · exact hnew bq hbq hcolor.symm
    · have hqeq : bq = x := by simpa using hbq
      subst bq
      exact absurd rfl hnei

theorem unionStep_preserves_inv {pre : List (Nat × Nat)} {state b i packed : Nat}
    (hb : b < 8192) (hc : colorAt packed i < 13)
    (hinv : unionInv pre state packed)
    (hnoerr : (colorUnionStep state b i packed).testBit 169 = false) :
    unionInv (pre ++ [(b,i)]) (colorUnionStep state b i packed) packed := by
  obtain ⟨holderr,hover,heq⟩ := colorUnionStep_no_error_spec hc hnoerr
  obtain ⟨hdisj,hbits⟩ := hinv holderr
  intro _
  constructor
  · refine indexedDisjoint_append_single hdisj ?_
    intro q hqmem hqcolor
    exact disjoint_current_of_no_overlap hb (fun v hv => hbits (colorAt packed i) v hc hv)
      hover hqmem hqcolor
  · intro d v hd hv
    rw [heq]
    exact updated_segment_testBit hb hd hv (fun c hc => hbits c v hc hv)

theorem unionStep_preserves_inv_any {pre : List (Nat × Nat)} {state b i packed : Nat}
    (hb : b < 8192)
    (hinv : unionInv pre state packed) :
    unionInv (pre ++ [(b,i)]) (colorUnionStep state b i packed) packed := by
  intro hnoerr
  by_cases hc : colorAt packed i < 13
  · exact unionStep_preserves_inv hb hc hinv hnoerr hnoerr
  · unfold colorUnionStep at hnoerr
    rw [if_neg hc] at hnoerr
    rw [Nat.testBit_lor] at hnoerr
    have hbit : (1 <<< 169).testBit 169 = true := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      simp
    rw [hbit] at hnoerr
    simp at hnoerr

theorem colorUnionGo_preserves_inv
    (pre rest : List (Nat × Nat)) (state packed : Nat)
    (hbounds : ∀ bp ∈ rest, bp.1 < 8192)
    (hinv : unionInv pre state packed) :
    unionInv (pre ++ rest) (colorUnionStateGo rest state packed) packed := by
  induction rest generalizing pre state with
  | nil =>
    simpa [List.append_nil, colorUnionStateGo] using hinv
  | cons bp rest ih =>
    simp only [colorUnionStateGo]
    have hnext := ih (pre ++ [bp]) (colorUnionStep state bp.1 bp.2 packed) ?_ ?_
    · have hcast : (pre ++ [bp]) ++ rest = pre ++ bp :: rest := by
        rw [List.append_assoc]
        rfl
      rw [← hcast]
      exact hnext
    · intro bq hq
      exact hbounds bq (List.mem_cons_of_mem bp hq)
    · exact unionStep_preserves_inv_any (hbounds bp (by simp)) hinv

theorem zipIdx_fst_mem {α : Type} {l : List α} {x : α × Nat}
    (h : x ∈ l.zipIdx) : x.1 ∈ l := by
  obtain ⟨_, hi, hx⟩ := List.mem_zipIdx h
  rw [hx]
  exact List.getElem_mem (by simpa using hi)

theorem zipIdx_fst_eq_of_snd_eq {α : Type} {l : List α} {x y : α × Nat}
    (hx : x ∈ l.zipIdx) (hy : y ∈ l.zipIdx) (h : x.2 = y.2) : x.1 = y.1 := by
  rcases x with ⟨xv, xi⟩
  rcases y with ⟨yv, yi⟩
  simp only at h
  cases h
  obtain ⟨_, hxi, hxv⟩ := List.mem_zipIdx hx
  obtain ⟨_, hyi, hyv⟩ := List.mem_zipIdx hy
  exact hxv.trans hyv.symm

theorem indexedDisjoint_of_unionColorCertificateOK {blocks : List Nat} {packed : Nat}
    (hrow : unionColorCertificateOK 13 blocks packed = true) :
    indexedDisjoint blocks.zipIdx packed := by
  simp only [unionColorCertificateOK, blocksBoundOK, colorBoundOK, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨hbnd,_hcolor⟩,herr⟩ := hrow
  have hbounds : ∀ bp ∈ blocks.zipIdx, bp.1 < 8192 := by
    intro bp hp
    exact hbnd bp.1 (zipIdx_fst_mem hp)
  have hinv := colorUnionGo_preserves_inv [] blocks.zipIdx 0 packed hbounds unionInv_nil
  have herr169 : (colorUnionStateGo blocks.zipIdx 0 packed).testBit 169 = false := by
    change (colorUnionState blocks packed).testBit 169 = false at herr
    exact herr
  have hout := hinv herr169
  simpa using hout.1

theorem disjointGroupsOK_of_indexedDisjoint {blocks : List Nat} {packed : Nat}
    (hd : indexedDisjoint blocks.zipIdx packed) :
    disjointGroupsOK (colorGroups blocks packed) = true := by
  rw [disjointGroupsOK]
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  intro g hg a ha b hb
  by_cases hab : a = b
  · exact Or.inl hab
  · right
    rw [colorGroups, List.mem_map] at hg
    obtain ⟨c, _hc, rfl⟩ := hg
    rw [List.mem_filterMap] at ha hb
    obtain ⟨bp,hbp,hae⟩ := ha
    obtain ⟨bq,hbq,hbe⟩ := hb
    have hacolor : colorAt packed bp.2 = c := by
      by_cases h : colorAt packed bp.2 = c
      · exact h
      · simp [h] at hae
    have ham : bp.1 = a := by
      by_cases h : colorAt packed bp.2 = c
      · simp [h] at hae
        exact hae
      · simp [h] at hae
    have hbcolor : colorAt packed bq.2 = c := by
      by_cases h : colorAt packed bq.2 = c
      · exact h
      · simp [h] at hbe
    have hbm : bq.1 = b := by
      by_cases h : colorAt packed bq.2 = c
      · simp [h] at hbe
        exact hbe
      · simp [h] at hbe
    have hneidx : bp.2 ≠ bq.2 := by
      intro hsame
      have hfst : bp.1 = bq.1 := zipIdx_fst_eq_of_snd_eq hbp hbq hsame
      exact hab (ham.symm.trans (hfst.trans hbm))
    have hcolors : colorAt packed bp.2 = colorAt packed bq.2 :=
      hacolor.trans hbcolor.symm
    have hz := hd bp hbp bq hbq hneidx hcolors
    rw [ham,hbm] at hz
    exact hz

theorem unionColorCertificate_imp_colorCertificate {blocks : List Nat} {packed : Nat}
    (hrow : unionColorCertificateOK 13 blocks packed = true) :
    colorCertificateOK 13 blocks packed = true := by
  have hrow0 := hrow
  simp only [unionColorCertificateOK, Bool.and_eq_true] at hrow
  obtain ⟨⟨hbnd,hcolor⟩,_herr⟩ := hrow
  have hd := indexedDisjoint_of_unionColorCertificateOK hrow0
  rw [colorCertificateOK]
  simp only [Bool.and_eq_true]
  exact ⟨⟨hbnd, disjointGroupsOK_of_indexedDisjoint hd⟩, hcolor⟩

theorem proper_coloring_of_unionColorCertificateOK {blocks : List Nat} {packed : Nat}
    (hrow : unionColorCertificateOK 13 blocks packed = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ blocks.toFinset.image (decode 13) →
      B ∈ blocks.toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  colorCertificate_sound (unionColorCertificate_imp_colorCertificate hrow)

theorem proper_coloring_completeBlocks_of_unionCertificateOK {large : List Nat} {packed : Nat}
    (hrow : unionColorCertificateOK 13 (completeBlocks 13 large) packed = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_of_unionColorCertificateOK hrow


end E19Split

namespace CanonicalHard319Leaf
open E19Split E19AtomicMask

def rowPackedOK (r : List Nat × Nat) : Bool :=
  unionColorCertificateOK 13 (completeBlocks 13 r.1) r.2

def rows0 : List (List Nat × Nat) := [
  ([7,56,193,776,1041,2057],9538488695338167345424183760897520446384735372707949342716270360714574956803586),
  ([7,56,74,448,1537,2057],12313373865836951711930958911733427602908167441053889638355966662582492827378228),
  ([7,56,193,776,1042,2057],13049719909691861416159623881141573550890271475748628213794721858042192950549180),
  ([7,56,193,776,1090,2057],3077644036743894832941749975682199916967639985035660956880969718534030215176643),
  ([7,56,193,769,3073,4105],9496796828087859983253202703622087528490245792921468931663263321453031498266114),
  ([7,56,193,776,3073,4105],9496796828087859983253202703622087528490175795792900228719888419265893009798658),
  ([7,56,448,1537,2058,4105],13005529029215299790202504709835920032167840486829446872534383496559262727652881),
  ([7,56,81,448,1537,2057],5621083390570778161108590875134540616657370471786603504674613163128917321650967),
  ([7,56,81,448,1537,2058],5621083390570778161108590875134540616657370471786603504659872275401494129349399),
  ([7,56,73,145,448,3584],21497159637424517531284882819657784763271082985087309939270989010288314351391316),
  ([7,56,193,769,1033,2065],1421014490924401227444810298952396098145434947279034210610651558140768446286768),
  ([7,56,448,1537,2065,6152],19157332784873551220290309614480107520181095565071798985157755205576368427394612),
  ([7,56,193,776,1042,2305],1885598883015343634009785796788108336585148143317026624748571004218596795769873),
  ([7,25,97,385,1537,6145],6759714270534066653739195477390208993417958792444259737626508519484770636613948),
  ([7,56,448,1537,2058,6145],19157332784873551220290309614390215183907991294004997501713181945998130133165620),
  ([7,56,74,193,776,3073],9496796828087859983253202703622087528469522251194394205886709081812331241104513),
  ([7,56,138,448,1537,2120],13492310362026104990017742659377414357231535234090011400705598470062456030250544),
  ([7,56,193,776,1041,2058],2239675732538058441042883745277227666862291736601465473055123056597664812974214),
  ([7,56,193,776,3073,4106],9496796828087859983253202703622087528490175795792900228086566892041026737354369),
  ([7,56,82,448,3584,4105],23291868169659925288609247994450564712794679666106426767488288519970820921318000),
  ([7,56,73,146,448,3584],21497159637424517531284882819657784763271082985087309939271014298122138240198228),
  ([7,56,448,1537,2066,2120],12045902508102315612621664107719175129235288606314759875745238555198765837785093),
  ([7,56,448,3584,4105,4162],22892196960173425426897329834881947454181458772504190059058639686817050306156747),
  ([7,56,448,1537,2058,4162],16757469015710748815343140007158303614082133810004662117365292526438207069004297),
  ([7,56,448,1537,2120,4610],13494104822320967026523720314541295770912398614400278518882842972731091117564976),
  ([7,56,448,1537,2562,3076],3093993417106060356760556577786757056344070454486793579601376928507136512381057),
  ([7,56,193,776,1090,6152],4401944901645947401396265367732967178064891116929168850007954409727031061919362),
  ([7,56,448,1537,2120,2192],3073735044733036682013962466553210565575514163324651353243587441310844216365185),
  ([7,56,448,3584,4105,4672],22264426000627804449823352409851074506434735485423931801273774284616476069933964),
  ([7,56,73,448,1537,2193],692240540248327338726616236954173797247675482524572262914119491006608271171),
  ([7,56,193,769,1033,6161],1074693579503405123197285000791491245883979372027854446379868347609680131586),
  ([7,56,448,521,578,3137],5725397022908095136185153572733570308365392249689112377198210420262395720774)]
set_option maxRecDepth 10000000 in
theorem ok0 : rows0.all rowPackedOK = true := by
  decide +kernel

def rows1 : List (List Nat × Nat) := [
  ([7,56,193,776,1042,3329],550562948663288903914262117887724897897510173735432742350524646096486613126),
  ([7,56,193,265,529,7169],3977437184729009554992128895743568021627050944313151809892822484032238031889),
  ([7,56,193,776,1090,7169],3652588941839590318098006457639134192087324530965579166943969460275289298875),
  ([7,56,193,273,776,3082],5070890942221238164903030171414596342458847718697877932643603408025976643968),
  ([7,56,193,273,776,3090],2318553913107387691223926441314157591066770949107684704692754099365031908946),
  ([7,56,448,1537,2057,2626],3006198015859411391126228311511105891174634426095255600809152640483669993012),
  ([7,56,193,266,769,3138],2318553913107387742036947913958511576928337997861824525372006834108014999169),
  ([7,56,193,265,529,3330],467849561084140311904333352467940462935222539618772771932285823148155909137),
  ([7,56,82,448,521,3586],1377749107731613136348609996267090161045407381866226587114375858520011969559),
  ([7,56,193,776,1033,7170],3394123392542593226238470663286874762690996067050497146205191482014672392499),
  ([7,56,82,448,521,7170],3252028152016154982616376626173487381289769270852236407302251692152882496261),
  ([7,56,193,776,1042,2148],3675501311374983159807212075994010660420065247129679134169403358566152566048),
  ([7,56,193,266,769,3140],4531537894911532473400908669065123892935592189769291788810504951338340271265),
  ([7,56,193,322,521,3588],264627936778681477609831929925393689325714689609831292306917470802746497472),
  ([7,56,73,146,448,3588],5166634132183677014516799069103670177687780752631953022222737788545664579115),
  ([7,56,193,266,769,7176],2097877432815875717279121713480153093588710443836288384425483207319891614567),
  ([7,56,193,266,848,3585],391279200003772117047682544460105942180838363501316558310869238761981304),
  ([7,56,193,776,1042,3392],1196946470352642557292593207504198866753726163918583639826607070136396616385),
  ([7,56,82,448,521,3648],1398193310805572664061914497517257313052233709528322103885287422587163092868),
  ([7,56,193,265,529,3840],3173856205915674555279501700029022202096857532397082385883476104076616944487),
  ([7,56,73,448,1537,2562,3076],11204095845409819357864437351150098996204018996332169574335306436152634140483),
  ([7,56,137,448,522,1537,2113],91636609622513852106895027535059897754962927118850201734315934254859052400710),
  ([7,56,84,137,448,1537,2058],9499509944896336027011084852943340041508784214488717558881480291212031866136),
  ([7,56,138,265,448,1537,2120],8748713526460967454644083897055148689298796029595245557148993376267552446003),
  ([7,56,193,776,1033,1090,6152],17195097272054482036704161592706903037661408224256559494370894165445663340034),
  ([7,56,193,273,776,1090,2057],81257336375465170457543824018907778075576072287929217224929435777304712257920),
  ([7,56,193,266,592,1057,2057],5550837855667675543520381100467037293373543479757735200722375167463396613000),
  ([7,56,74,193,776,1041,2057],7365620654579908243837484129684508591569129960483008074990636466174072734224),
  ([7,56,140,193,776,1090,2057],27148285684644372272683176366237573237413784825825852950694765214169981265420),
  ([7,56,448,1537,2057,2562,3076],12085911785570548268595924131979519796472756470145618383009041055826556702849),
  ([7,56,193,776,1042,1344,2057],74201409213711998609253112563186928179814386641749017016897903649600582390313),
  ([7,56,448,1537,2058,2113,4105],48099116663425593007516728121514267098136660144584321617227600630583804913204)]
set_option maxRecDepth 10000000 in
theorem ok1 : rows1.all rowPackedOK = true := by
  decide +kernel

def rows2 : List (List Nat × Nat) := [
  ([7,56,74,193,776,3073,4105],8809007194481399936916227624672385864119237681013272529929123957243863370806),
  ([7,56,193,776,1041,2058,4105],8748733330226790785323764629989170573498375671547930470719839773063353155718),
  ([7,56,448,1537,2120,2192,4105],48099116663365139695122245837893165037751503803804091926474881731633380615732),
  ([7,56,81,448,1537,2057,2562],11216560911236100505852820012379328211762165378405202549248067997723105342737),
  ([7,56,81,448,1537,2562,4105],11216560911236100505852820012379327427751591992562982729632972465033549886737),
  ([7,56,81,448,3584,4105,4162],29616813196417934520652232795444393032394533774114968487864343990924178768194),
  ([7,56,82,145,448,1537,2058],87086645389048452583171551831307889435027788681198722777743375968351911233042),
  ([7,56,73,145,448,530,3584],52334691034154425043765019214296866851116577915934440708816979464131766098775),
  ([7,56,193,273,776,1090,3073],37096862609718203125130424641075145723391485134801478673288930436887687140946),
  ([7,56,73,146,273,448,3584],50705021794040452716959173045160694919857514516013913980770679721749379627079),
  ([7,56,448,521,1089,2065,2120],9153493521768882099925859005393634816690975861068445911688461170258742776769),
  ([7,56,193,776,3073,4106,4113],37096862609718203059582823060975909998632295892119286901055094646724667979345),
  ([7,56,97,448,1537,2065,2120],82522720071577104533173033466652324941271176729616949934656902842573929537628),
  ([7,56,82,448,545,3584,4105],82844224577521047304167096588339674077430027322486618433384093566103274478471),
  ([7,56,193,274,545,776,3073],25644800626000651701629337811537745115064865921864593345210035506868928432501),
  ([7,56,74,193,776,1041,2081],7365620654579908243837476429828576316603577185749582809466257735614185095696),
  ([7,56,193,776,1041,2058,2081],8748733330226790785323778125125036212255686027304298731373023950131395248150),
  ([7,56,193,769,1033,2065,4129],11075848901735311703919880321523862453390366798946298167002514709531823842627),
  ([7,56,82,448,641,3584,4105],37578583286198468852486093398843747920004010635088275697868855114207506880691),
  ([7,56,73,448,530,1153,3584],52334691033661486364462204769339444755194417904760307730606801476557189053271),
  ([7,56,448,578,1153,3584,4105],5042209479435835187529660594697321029021908674815450262201286536403956532997),
  ([7,56,193,776,1090,1281,2065],11216347873737659411674631307947988342160340013945092402158188896906083762705),
  ([7,56,138,193,776,1090,2057],7365620654579908242046372266441398991697301834071500884408736783316840105232),
  ([7,56,448,1034,1537,2057,2562],52704279573932149006702869692771591618748092673879813870750923279160462156848),
  ([7,56,193,273,776,1090,2058],31731176257914487501628343442520061432225657815806292353206593196924966708262),
  ([7,56,193,776,1041,1090,2058],8748733330226790781830167196807330205466891788847578261706663438710920921222),
  ([7,56,98,193,776,1042,2058],50836851193266497407972924070569001988495469971550004422744492624618901256040),
  ([7,56,193,776,1090,2057,4106],91411445380910599152825439647889991697667439738529127322966408080612647794177),
  ([7,56,448,521,1042,2065,4106],52704320257533701481550338115160790598420128775346021981133319538248821875856),
  ([7,56,193,776,1090,3073,4106],37096862609718203125130424641075137202721017434502353510314772266334656542337),
  ([7,56,82,448,1537,2120,4113],47054306672274670361803375428085526879974410033989050791907671787617245037573),
  ([7,56,146,448,522,1537,2113],29563278771193844453465294008351074248339075508903516691526450391884608050005)]
set_option maxRecDepth 10000000 in
theorem ok2 : rows2.all rowPackedOK = true := by
  decide +kernel

def rows3 : List (List Nat × Nat) := [
  ([7,56,146,448,578,3584,4105],84264583693153326743554631448770685195715282259281824768328804581473614072392),
  ([7,56,193,274,776,1090,2065],11216347873354110232040458301922188524802555811594048385034480413005785883153),
  ([7,56,98,448,521,1042,2113],11075848901528611303944932513434191210857994931320544604458718221728860497986),
  ([7,56,448,530,1537,2082,6152],60907564287608617879332812713196323732488697938146527456548831607056886411954),
  ([7,56,76,448,1537,2058,4161],51720400043336344008142597265078747793217419584969942637198418915316164093383),
  ([7,56,74,140,193,776,3073],25181502569482488415956635201365747484758826624623978394286086733659345335322),
  ([7,56,448,524,1537,2058,6145],74833331190912309454259021931211778062296824432078517990148060157889599653424),
  ([7,56,193,776,1036,1090,2065],44198205626927711241551082894595643121079143775931890451043055782724688683332),
  ([7,56,193,776,1090,2060,2065],44198205626927711241551082894595643120972808132417526448624565483150427640132),
  ([7,56,448,532,1537,2120,4114],12006777518514170788354559560268611754341969287831380953734184282017978761345),
  ([7,56,448,1044,1537,2120,2562],48099168253750582287916865408131992571401542429402692265236424440153744229938),
  ([7,56,193,274,776,1096,3073],40810917991530275494408077471448467001056755099409503866817973462775552366212),
  ([7,56,74,448,656,1537,2184],52704337351730036130357255331448679331014831863602826316344605038806445803040),
  ([7,56,193,322,776,1042,2321],9096611668170613597574298426126395242428580754375589937588166281976313426),
  ([7,56,193,776,1042,1281,2577],6140063312042676074342904319220723276612121095902886595755663473237958931),
  ([7,56,193,776,1090,1569,2320],2135916589216928131049155332020568382734802875406983684314254132185219094),
  ([7,56,84,193,266,529,3105],19808167739906675037801780241857019756734091049509122802734739525436248204),
  ([7,56,82,448,521,1057,6209],18720710049629327744960105865871969956060219972166051249529612569683380294),
  ([7,56,82,193,266,769,7169],10640948695945444976466129286877659027359327734644568724391271920579451788),
  ([7,56,76,193,266,529,3090],20113286761960938316546233681690024907761085235333347897781897598647563096),
  ([7,56,193,266,592,1057,2146],19838216888344736597452453744858268191666959522906538516008901330732683656),
  ([7,56,73,146,273,1794,2316],5323254389304171581642866753228676619191331850050801068704139934408739),
  ([7,56,73,448,530,612,3584],21775998038539050132077853783208578319326203725019307668805175367100340515),
  ([7,56,448,585,1170,2340,3584],1088695071755551447900148435079914527124228261048056134756501796422),
  ([7,56,82,193,776,1034,6212],4198021794935171753151458121846836992843511442249144208197293694501741441),
  ([7,56,82,140,193,776,3344],22265780756730657131835160052298507234830430555325612943085118729233639772),
  ([7,56,448,521,578,1089,3712],22366686867182114206739558823823109533829960384124212129284135300715262793),
  ([7,56,138,265,448,1537,2120,4114],189068169043700971157025488270707214573631372631868847499296807076779819082),
  ([7,56,74,193,776,1033,1042,2065],152463275491974833768562877862702712059283737988284870976829261385641138326),
  ([7,56,140,193,776,1033,1090,2058],28771955681952766570493641665786714811331619087886001420044303455451366940),
  ([7,56,74,146,289,448,1537,2057],20005299228060257090665859276727677126360378845522044803934280441350234628),
  ([7,56,74,193,776,1041,2081,4105],34174739571198401505171008301269672706781299402598228023277249930089139222)]
set_option maxRecDepth 10000000 in
theorem ok3 : rows3.all rowPackedOK = true := by
  decide +kernel

def rows4 : List (List Nat × Nat) := [
  ([7,56,193,776,1041,1090,2058,4105],34174739571198401491524090612528633603701832015714350342758503536186048646),
  ([7,56,82,145,448,1537,2562,4105],340185094525739646409997024996709341476896982524361671233379608460669306386),
  ([7,56,73,100,145,448,530,3584],69321736924450509875337577110684107671039028747059193097708100014949176624),
  ([7,56,73,145,448,530,1092,3584],204432386852165694622713822477854588248088423618456886218334540683643689815),
  ([7,56,74,140,193,273,776,3073],106605496989727370283632795285191289216223251999256439513003362782175453704),
  ([7,56,273,448,656,1537,2120,4114],183805885438573194530835041457469195094849585243973575206937468559021465861),
  ([7,56,193,529,776,1033,1090,2320],145545786690729817817115530142670364611687513022393748736675470238725649922),
  ([7,56,193,290,529,776,1042,2058],353615468500867612806346968784888902627509901997349267369640983737999661866),
  ([7,56,193,274,529,776,1096,3073],159417648404415138650031552622844576742725387257234692826953428897481053828),
  ([7,56,82,448,641,1041,3584,4105],198298019053324175161255648751423748717241711844955275024755233874285981884),
  ([7,56,73,100,448,530,1041,3584],353778815883472133075893718307107006704297894407096539571520592765090052218),
  ([7,56,82,148,193,776,1033,2065],317411470216660822095839134388474053725309382683482377898088374826055042327),
  ([7,56,73,448,530,1153,2065,3584],204432386850240181111180488205492410478159465100741882678289292908613235799),
  ([7,56,146,193,266,592,1033,2065],98244731028501831320303715056475361413932104363083831429865326181069361942),
  ([7,56,74,193,776,1042,3073,4113],144909619569211730701495402581933610112304268854347000553785679302806955089),
  ([7,56,193,274,776,1096,3073,4113],291807461566600904544875078964024847485653649834509703505096816579696014722),
  ([7,56,193,545,776,1090,1281,2065],187887269731111646239549052166408107552885947099917231873509141010386859716),
  ([7,56,138,448,578,1089,3584,4105],18505813290119874378273439994505694975067830613819176390324888730154861570),
  ([7,56,82,448,546,1089,3584,4105],325477060491336976211593779067300146338499283786911610887934241061694091857),
  ([7,56,84,448,578,641,3584,4105],19696130777400726643966530655882683256555756260941960215057218928361107973),
  ([7,56,146,448,578,1153,3584,4105],19696130779046231201287736697948449458318984279418267347389995971038444037),
  ([7,56,448,656,1153,3584,4105,4162],198028848345631760708506286646318812795264624782936326453153300143965697553),
  ([7,56,138,193,776,1090,1281,2065],292761829040209495264157340285358557313071197050586531964260411774486590514),
  ([7,56,138,193,776,1090,2060,2065],145545786977205922645156027010791656836801282048618143638722144629856363089),
  ([7,56,73,266,448,530,1153,3584],198028848347317948087067069595938985127877352513395897442161458244327211025),
  ([7,56,82,193,386,776,1033,2058],317411470216660844976873996619847382298980185917697488878286738344629246856),
  ([7,56,146,448,592,1537,2058,4105],198448624103016659387643001685035192582982075455931768707878718527742108177),
  ([7,56,98,193,324,776,1042,2058],198581449973697255499963578617184549691226973491300440812840252918108043112),
  ([7,56,98,193,266,592,1033,2066],106047990956034849580290658730869130394151106069037862151993061257976196261),
  ([7,56,148,162,448,578,3584,4105],198298019053403900630398428303317999676692519217176783522222968712452913932),
  ([7,56,193,274,546,776,1096,3073],43807683584789932326820930315031643183463833956116146623408092088086312306),
  ([7,56,146,448,592,770,1537,2058],85770925809960973516980868710490443073541753848798569889003807771828949767)]
set_option maxRecDepth 10000000 in
theorem ok4 : rows4.all rowPackedOK = true := by
  decide +kernel

def rows5 : List (List Nat × Nat) := [
  ([7,56,74,448,656,1537,2057,2562],43262429510615601333399892527136328876864199381622601414239963352686880067),
  ([7,56,76,193,273,776,3073,4106],98365244412040970374830606255334953109332666567439210803796529938352642835),
  ([7,56,76,193,273,776,1090,2058],123949907257478466803235716572343989969635291497595173791511260828080423206),
  ([7,56,74,140,193,776,3073,4113],98365244412040970374830606255095475987823585411573007780173158346839372826),
  ([7,56,84,193,266,648,1033,2060],106047990956034875099981091057591410397105868109333045409206732871668572683),
  ([7,56,193,273,776,1096,3073,4106],98365244412040970446488025039452676200842280642455437162071261042664952083),
  ([7,56,140,193,776,1090,2058,4168],317411470216660819931529906039282734630960051526368248256311158940245233799),
  ([7,56,193,776,1090,1160,2060,2065],43813858880296493571781685570968888646091441042403874043475155644149137937),
  ([7,56,193,776,1042,1664,2084,2368],198227063139107936555960638775866262331661342375278099108747076632809404471),
  ([7,56,74,193,776,1036,2322,3073],87362624595512949554002789513458670864417165532287275099891231890000710),
  ([7,56,193,322,521,1034,1041,2124],48481799310150532921150070900371480165256439078957171972136178095037350),
  ([7,56,76,82,448,521,1041,3648],48429677425938224229478544645401569009206811587444308230805775378432166),
  ([7,56,193,273,290,776,1033,1042,2058],568538230379710635270129666501224063202092493230409693365038311324128768),
  ([7,56,193,776,1033,1090,2060,2065,4106],335041765132836080812295483654601272138528723616216080777028618436355121),
  ([7,56,193,776,1033,1042,1664,2084,2368],733934217286748083042186839933654365049745790622192360132171993566372676),
  ([7,56,98,193,266,592,769,1057,2057],568538230379710635266791155007573062730489218888586279046208221553584897),
  ([7,56,76,193,322,776,1042,1057,2057],775708788959754904296731913011411078194397079518005695043929029923442796),
  ([7,56,193,776,1036,1057,1090,2065,4105],133495076449993755826266350662994234943865060367528592703568980285734934),
  ([7,56,76,138,193,776,1090,3073,4105],1238010483940731974099618112029572951919571597863404314705282251095101574),
  ([7,56,84,193,776,1036,1090,2065,4105],674411096602290515770737959207086839291699122718427554756532151982887492),
  ([7,56,193,776,1041,1090,1160,2058,4105],1239888555533847511010450239252306608589742914142251298391298995859755360),
  ([7,56,81,448,530,1034,1092,1537,2120],568538571359108415419732510797458638976332668953477746074934466844427137),
  ([7,56,81,448,1090,1537,2120,4105,4610],1398243357371696937219431565082510147366440841385837095662308821949303972),
  ([7,56,193,273,776,1042,1060,1096,3073],566053201442233324052890915311498660668169137391098980997011877531948114),
  ([7,56,193,273,776,1042,1664,2084,2368],112389525785078620695670571327682641096867835481150646781816142947582993),
  ([7,56,193,529,776,1042,1664,2084,2368],955223109885566013480671204910574063334555367959112215277739679246854054),
  ([7,56,82,138,148,193,776,1281,2065],1143600894688318341180035461649055716752381857972392220019412214796992562),
  ([7,56,97,448,522,1090,1537,2065,2120],1259196778435929953285627461893416449581427547565765562200842676431446108),
  ([7,56,146,161,448,592,770,1537,2058],335042678945160052800706950720709802696803476995087135876292077803672327),
  ([7,56,73,98,146,273,292,448,3584],76938010849178564684716914180865346152837245488514799864176826895721216),
  ([7,56,193,776,1042,1664,2084,2368,3081],277217152796726971523401514783910208518880310932067725922301800458496),
  ([7,56,193,776,1042,1664,2084,2368,2577],154092564280400423532295024431425445482446202164914877992205770390370)]
set_option maxRecDepth 10000000 in
theorem ok5 : rows5.all rowPackedOK = true := by
  decide +kernel

def rows6 : List (List Nat × Nat) := [
  ([7,56,193,273,776,1033,1042,1664,2084,2368],1531149244935835691560297350377807774504276691307883843137024208365861),
  ([7,56,193,529,776,1033,1042,1664,2084,2368],4467194381312970982639357413629454632583870461851536041997293897527634),
  ([7,56,193,529,776,1042,1664,2057,2084,2368],2465545979985957120595718463075967107687357955070119593937057955281762),
  ([7,56,193,776,1033,1042,1664,2065,2084,2368],1531149244935835691560300271775428782015908232486977558717784735316261),
  ([7,56,193,289,529,776,1042,1664,2084,2368],3525445881549779740690754056226087443318903109919440555076565528107827),
  ([7,56,193,273,545,776,1042,1664,2084,2368],3525445881549779743683906554984391207880287530750449280341918914775859),
  ([7,56,193,273,776,1042,1057,1664,2084,2368],2220853725013591010259704822637047391275771931073769403756592407713362),
  ([7,56,193,529,776,1042,1057,1664,2084,2368],4467194381312970963593651123392880005834812034309677493421392679023954),
  ([7,56,193,273,776,1042,1664,2084,2368,3073],525039643664836603737571174743791699227479112306850074943378408353926),
  ([7,56,193,529,776,1042,1664,2084,2368,3073],525039643664836603737566893000713581347835937448941726739444236824710),
  ([7,56,193,529,776,1042,1664,2058,2084,2368],5190768581516571362895011672508714708635440440206984936323135365547383),
  ([7,56,162,193,273,776,1042,1664,2084,2368],439021585097963362081818183040456193472531180118803533325143665821713),
  ([7,56,162,193,529,776,1042,1664,2084,2368],2220853725013591020595441190533884240402498686900368610888786059160402),
  ([7,56,193,529,578,776,1042,1664,2084,2368],2220853725013578846076345988336925583486511544622025603284535702140498),
  ([7,56,193,776,1033,1042,1664,2084,2178,2368],2866930535829042525399999753702046257717776897622898076103879940334404),
  ([7,56,193,529,776,1042,1664,2084,2178,2368],2436567952494447910396611547664984496456782410384610175167091970493445),
  ([7,56,193,273,776,1042,1664,2084,2368,2562],4423995404955758811024351368976984806774404009871350134039926805264723),
  ([7,56,76,193,529,776,1042,1664,2084,2368],1330274202418716755092117910701517936429262567126917727652483778503522),
  ([7,56,193,529,776,1036,1042,1664,2084,2368],3731340272990492240158871894182001008222284857594816153364635321771936),
  ([7,56,193,529,776,1042,1092,1664,2084,2368],2433520859386185756055778031015818783925204121106831201780882735203876),
  ([7,56,193,273,776,1042,1664,2084,2368,3081],128183506754110498959367962578829985849334354496092619734205607942),
  ([7,56,193,529,776,1042,1664,2084,2368,3081],600509973741366242980554372526008260088571066947909142045114596194),
  ([7,56,193,776,1033,1042,1664,2084,2368,2577],1090628853203443868274375851063115041018044140064298787340355674450),
  ([7,56,193,529,776,1042,1313,1664,2084,2368],1090623630654799954387380212551155458384363345825881375832183289170),
  ([7,56,193,273,776,1042,1664,2084,2186,2368],107183004199087109787646780090374134061419399360482849571381199377),
  ([7,56,193,529,776,1042,1664,2084,2186,2368],319521581107784864936078669209329381341027777972107895808692749058),
  ([7,56,193,610,776,1033,1042,1664,2084,2368],373815733626914422801297848907671886345116762341194646940116551989),
  ([7,56,193,529,610,776,1042,1664,2084,2368],542200616458393279356360045119225660240727081750092475203580278354),
  ([7,56,193,418,776,1033,1042,1664,2084,2368],739773741870490642259211975705596760845857018757182613184062915140),
  ([7,56,193,418,529,776,1042,1664,2084,2368],686278765677285302271052383997410536535582353776339367501911793920),
  ([7,56,193,529,776,1042,1100,1664,2084,2368],739773741872118918385230276970351922113657380150177733824323631206),
  ([7,56,193,289,529,776,1033,1042,1664,2084,2368],13771272974803827112073258032121971200873476971999421770413569624883)]
set_option maxRecDepth 10000000 in
theorem ok6 : rows6.all rowPackedOK = true := by
  decide +kernel

def rows7 : List (List Nat × Nat) := [
  ([7,56,193,273,545,776,1033,1042,1664,2084,2368],8675209863334339930595024358008395633579507116560988414144014521858),
  ([7,56,193,529,776,1033,1042,1664,2058,2084,2368],17449978052003792900934989896994746078998895364938635964242526351698),
  ([7,56,162,193,273,776,1033,1042,1664,2084,2368],5981051738030608170108337973295739779062138945798158492792612362789),
  ([7,56,162,193,529,776,1033,1042,1664,2084,2368],17449978052003792900982939352290360015294302357939472701503105602850),
  ([7,56,193,529,776,1033,1042,1664,2084,2178,2368],17449978052814190012575555201990910104439271799010638296933898793298),
  ([7,56,193,273,776,1033,1042,1664,2084,2368,2562],5981039710362265193655893369516761011474813889935864756854320490789),
  ([7,56,76,193,529,776,1033,1042,1664,2084,2368],13619630043954321801974209069875087133340619921349683969725802390097),
  ([7,56,193,529,776,1033,1042,1092,1664,2084,2368],17449978052003499871457499995919343756654578958065761165835890209106),
  ([7,56,193,273,776,1042,1057,1664,2057,2084,2368],16023106396177471182771941197553459673628316594801709992708187841307),
  ([7,56,193,529,776,1042,1057,1664,2057,2084,2368],11836379869953519944422887115873286089138671971572923924332301291876),
  ([7,56,162,193,273,776,1042,1664,2057,2084,2368],1714928066788919383132102277478246204816201654486964882678749874193),
  ([7,56,162,193,529,776,1042,1664,2057,2084,2368],9631038984320145002300528100984258395880868843794576182711714150498),
  ([7,56,193,529,776,1042,1664,2057,2084,2178,2368],5112345297724557838977258707343097092391365889070301876421544542978),
  ([7,56,193,273,776,1042,1664,2057,2084,2368,2562],550920163022950086570843786212798862387085524280156067416479896320),
  ([7,56,193,529,776,1036,1042,1664,2057,2084,2368],2578797628340712528124991625499522465647731677941645017409877386563),
  ([7,56,193,529,776,1042,1092,1664,2057,2084,2368],11423187002370759245549575758712717723865193075534830313634359581286),
  ([7,56,98,193,273,776,1033,1042,1664,2084,2368],16023106396177471233610504011761018284857021480558193456657332580379),
  ([7,56,193,273,776,1033,1042,1664,2084,2178,2368],18919209094098070358459357975829394439323351342346924470683553571120),
  ([7,56,100,148,273,290,448,1160,1537,2120,2562],21077147514917441575622677626648678445918584871792540928770940578710),
  ([7,56,98,193,529,776,1033,1042,1664,2084,2368],17281226365382167011489228170612315426110947103019338078986155861504),
  ([7,56,193,776,1033,1042,1664,2065,2084,2178,2368],5981051737289190194536419466240608846840638234346274322776915147045),
  ([7,56,193,289,529,776,1042,1664,2084,2368,3073],9126049892943676894616894518134283692823395915031433945011498162966),
  ([7,56,74,193,289,529,776,1042,1664,2084,2368],20276439771549106886629589520624038032088383173959415383039443947895),
  ([7,56,74,193,289,776,1042,1156,2084,2368,2576],5309666421231368105804021089336231513540404816149607609928989181495),
  ([7,56,138,193,289,529,776,1042,1664,2084,2368],20276439771549106886629589520624453415837065960261931543114329380467),
  ([7,56,193,289,529,776,1042,1664,2058,2084,2368],13771272974803827112073258032270844736401387225936660543588333148979),
  ([7,56,162,193,289,529,776,1042,1664,2084,2368],11269341562136711766163226380713904791813669259964724193142323173120),
  ([7,56,193,289,529,776,1042,1664,2084,2178,2368],2799100390165227373356822700750997984220330400104900865192404459955),
  ([7,56,193,273,545,776,1042,1664,2084,2368,3073],21328915008140511806669607119123283816165908390806622442965687233345),
  ([7,56,162,193,273,545,776,1042,1664,2084,2368],8675209863334339929644294966503258158519242276204010280342472715090),
  ([7,56,193,273,545,776,1042,1664,2084,2368,2562],10955648857825497609406526979972465209547565133605452414370854217493),
  ([7,56,193,529,776,1042,1057,1664,2058,2084,2368],20276439771549106796016488006132398591132735579931691366391131243890)]
set_option maxRecDepth 10000000 in
theorem ok7 : rows7.all rowPackedOK = true := by
  decide +kernel

def rows8 : List (List Nat × Nat) := [
  ([7,56,162,193,273,776,1042,1057,1664,2084,2368],18919209093608947243602458506878808635686637188173281081415351604768),
  ([7,56,162,193,529,776,1042,1057,1664,2084,2368],8675209863334339882876041865207578000393053807818500373690642031698),
  ([7,56,193,529,776,1042,1057,1664,2084,2178,2368],17449978052814188822218912062204995932623120077644479028188586587474),
  ([7,56,193,273,776,1042,1057,1664,2084,2368,2562],8675211915831143121574433488997626670196011593096580104645827040850),
  ([7,56,76,193,529,776,1042,1057,1664,2084,2368],9505940856977917046361485365093713555027009462849109876987127150628),
  ([7,56,193,529,776,1036,1042,1057,1664,2084,2368],17449978052003792826537699700747491849476042010735750749946024441170),
  ([7,56,193,529,776,1042,1057,1092,1664,2084,2368],17449978052003498681100856856133429584838427236699601897365455910226),
  ([7,56,193,529,776,1042,1281,1664,2058,2084,2368],2074428000396729773467786983436872605879184754768111808993940425072),
  ([7,56,162,193,529,776,1042,1281,1664,2084,2368],8675210308893099508567680940587837399453830418900915305205313268562),
  ([7,56,193,529,776,1036,1042,1281,1664,2084,2368],17449978090476800424895639785005645873867205751985470731148853917010),
  ([7,56,193,273,776,1042,1057,1664,2084,2368,2561],1714676324020294360225084257291231512919465026412935863355786748945),
  ([7,56,162,193,273,776,1042,1664,2084,2368,2561],1714676324020296073105003209109451647638088969975519106755883190289),
  ([7,56,193,529,776,1042,1664,2058,2084,2368,3073],2050936108065767983349870675559051392572435742011987047021370552454),
  ([7,56,162,193,273,776,1042,1664,2084,2368,3073],17393291744027520284702879717371779547775108249454186783739599996194),
  ([7,56,162,193,529,776,1042,1664,2084,2368,3073],19246722816821898070223882121560542025871500985036694998982724889376),
  ([7,56,193,529,776,1042,1664,2084,2178,2368,3073],11825554153103984076040272932464567735869985499499804863505506087529),
  ([7,56,76,193,529,776,1042,1664,2084,2368,3073],4129300603656278283967376066205572150795514701773158590822948684544),
  ([7,56,193,529,776,1036,1042,1664,2084,2368,3073],2050936108065767983349870675792996840395626217527361519407687020678),
  ([7,56,74,193,416,532,776,1042,2084,2368,3073],7026907415498199259503329305801169847026484088468789801424734756930),
  ([7,56,193,776,1033,1042,1664,2058,2065,2084,2368],10955684679317272127425116984772970855155798807041416969411858884132),
  ([7,56,193,289,592,776,1042,1156,2058,2084,2368],8675204914251867715406567020298605710358542343196221091079159178113),
  ([7,56,162,193,529,776,1042,1664,2058,2084,2368],8675209863334339924200942150452718249165193519623981424203219037009),
  ([7,56,193,529,776,1036,1042,1664,2058,2084,2368],20276439771549106886308639345740190336636886618307939675312997107031),
  ([7,56,193,529,776,1042,1092,1664,2058,2084,2368],20276439771549955355559135427013929742793162156191860916887766533492),
  ([7,56,98,193,529,776,1042,1664,2058,2084,2368],10955684679317272127424859353398742512042698165822644428110290777637),
  ([7,56,98,193,529,776,1042,1664,2084,2178,2368],5855851179129140052549302455506076057691594204650553314777322832658),
  ([7,56,73,98,164,448,524,530,1281,2192,3584],19181790899300813466880733194030971842541999694039437411125664566098),
  ([7,56,98,193,529,776,1036,1042,1664,2084,2368],11269341562136711766539428707475964529847889253873221894415098207010),
  ([7,56,98,193,276,776,1042,1537,2084,2184,2368],2611501220849665813318798070986183174895557913420483691554508579123),
  ([7,56,162,193,273,776,1042,1664,2084,2368,2562],20793898179587134171870739719658267847350438402624841687861384643267),
  ([7,56,162,193,529,776,1036,1042,1664,2084,2368],8675209863334339924200942150516520616336665321765029791489064135506),
  ([7,56,84,193,290,776,1042,1537,2084,2184,2368],6320963784125945071304575677849102557833626972027247833157199331845)]
set_option maxRecDepth 10000000 in
theorem ok8 : rows8.all rowPackedOK = true := by
  decide +kernel

def rows9 : List (List Nat × Nat) := [
  ([7,56,140,193,545,776,1044,1090,2082,2320,2624],11828613351959349491404644268637396967659775164040486240916259628308),
  ([7,56,193,529,578,776,1042,1664,2058,2084,2368],10955684679317317755665828565770916337761703849993764178878215227173),
  ([7,56,162,193,529,578,776,1042,1664,2084,2368],8675209863334292366534808962891901362191772551699000447519822145618),
  ([7,56,193,529,578,776,1042,1664,2084,2178,2368],2036968790899026356906170549725107199623680890752619498276291125379),
  ([7,56,76,193,529,578,776,1042,1664,2084,2368],5855851177010943872116842732075428631214546120091880003233526354962),
  ([7,56,193,529,578,776,1042,1092,1664,2084,2368],8675209863334585049775704124172106091857928670875111795233678374482),
  ([7,56,193,386,529,776,1042,1664,2058,2084,2368],20276439771494785516087963428113030503198678168395898400573438334323),
  ([7,56,193,529,776,1042,1664,2057,2084,2368,2562],5112487279488710550309455909064060626598031774361230959316635366402),
  ([7,56,162,193,529,776,1042,1664,2084,2368,2562],8675211915831143767557956482549929740616433839860476794383831885906),
  ([7,56,76,193,529,776,1042,1664,2084,2368,2562],19213838015278474529647967022908268997632877883099737271892916466520),
  ([7,56,76,162,193,776,1033,1042,1664,2084,2368],11198947407329530075766092921170678381446966908948206663036580291616),
  ([7,56,76,162,193,273,776,1042,1664,2084,2368],1714928066788919383132102277501756924971489834907718363397925143057),
  ([7,56,76,193,273,776,1042,1664,2084,2368,2562],20793898179587134171126689712766326007952527467796393520653284090147),
  ([7,56,140,193,529,776,1042,1664,2058,2084,2368],11442561398885620590146575242745068301047581346187018816719134696499),
  ([7,56,140,193,273,776,1042,1664,2084,2368,2562],2036949319328537731991570163290852342208097668304677900715930354059),
  ([7,56,140,146,292,448,784,1090,1537,2081,2120],21335810800640528976859113545864946233036318344496765805329358297286),
  ([7,56,148,193,273,546,776,1042,1664,2084,2368],2036968793246709509480181696413927348460930292316463045708133630347),
  ([7,56,74,193,276,529,776,1042,1664,2084,2368],18919209093608947182878718384281373855728679499890433601807376192560),
  ([7,56,162,193,532,776,1033,1042,1664,2084,2368],11836379869953520153326277402008095517224599704030762278455111657540),
  ([7,56,193,529,580,776,1042,1664,2058,2084,2368],8675209863334292367485726516870848567958566872135737084721960924753),
  ([7,56,162,193,273,580,776,1042,1664,2084,2368],1714928066788956315709292219397694631503855416870761800325870929937),
  ([7,56,162,193,273,388,776,1042,1664,2084,2368],5981051738073827910674395148334379091187189448719212088020807554082),
  ([7,56,193,273,776,1042,1057,1284,1664,2084,2368],21335810379288426385653119365039224943659992404495446080879867530049),
  ([7,56,162,193,273,776,1042,1284,1664,2084,2368],11836380107673078498016947655200411486669905881743276566393355285607),
  ([7,56,193,776,1033,1042,1284,1664,2084,2178,2368],9087510682509766574807021443692080060314450150037382479834018585190),
  ([7,56,193,529,776,1042,1096,1664,2058,2084,2368],20276439771549955355559135427049762503439451931290649921770812966263),
  ([7,56,162,193,400,529,776,1042,1664,2084,2368],8675209863611195154575191357929254287459101621834534275006254312274),
  ([7,56,193,529,776,1042,1664,2058,2084,2192,2368],10955684681245101365103649730961412287815107381929494630442066118437),
  ([7,56,162,193,529,776,1042,1664,2084,2192,2368],8675209863218876296113166998266340958538357899335774679195352001362),
  ([7,56,193,776,1033,1042,1664,2084,2178,2368,2576],5112487254892090542601805120815054732996538722562222859954915730210),
  ([7,56,162,193,529,608,776,1042,1664,2084,2368],1714928066788956479624659143695743847588344903938957422998598600722)]
set_option maxRecDepth 10000000 in
theorem ok9 : rows9.all rowPackedOK = true := by
  decide +kernel

def allRows : List (List Nat × Nat) :=
  rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9

theorem shardPackedOK : allRows.all rowPackedOK = true := by
  simp [allRows, ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9]

theorem row_properColoring {r : List Nat × Nat} (hr : r ∈ allRows) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 r.1).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 r.1).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  have hall := shardPackedOK
  rw [List.all_eq_true] at hall
  exact proper_coloring_completeBlocks_of_unionCertificateOK (hall r hr)

end CanonicalHard319Leaf
