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
