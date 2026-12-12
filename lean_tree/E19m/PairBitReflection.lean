import E19m.Mod
import E19m.PairDisjointLegality

/-!
Compact pair-bit reflection for anchored highclique certificates.

Pairs are encoded at position `a * 13 + b`, where `a < b` are the two endpoint vertices.  This
matches the `z=a*NV+b` layout used by the prototype bitstream generators.
-/

namespace E19PairBitReflection

open Finset

theorem pairNonempty (p : Finset (Fin 13)) (hp : p.card = 2) : p.Nonempty := by
  rw [← Finset.card_pos]
  omega

def loEndpoint (p : Finset (Fin 13)) (hp : p.card = 2) : Fin 13 :=
  p.min' (pairNonempty p hp)

def hiEndpoint (p : Finset (Fin 13)) (hp : p.card = 2) : Fin 13 :=
  p.max' (pairNonempty p hp)

theorem loEndpoint_lt_hiEndpoint (p : Finset (Fin 13)) (hp : p.card = 2) :
    loEndpoint p hp < hiEndpoint p hp := by
  have hle : loEndpoint p hp ≤ hiEndpoint p hp :=
    Finset.min'_le p (hiEndpoint p hp) (Finset.max'_mem p _)
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hsubp : p ⊆ ({loEndpoint p hp} : Finset (Fin 13)) := by
      intro x hx
      have hminle : loEndpoint p hp ≤ x := Finset.min'_le p x hx
      have hxmax : x ≤ hiEndpoint p hp := Finset.le_max' p x hx
      have hxmax' : x ≤ loEndpoint p hp := by
        rw [← heq] at hxmax
        exact hxmax
      have hxlo : x ≤ loEndpoint p hp := hxmax'
      have hxeq : x = loEndpoint p hp := le_antisymm hxlo hminle
      simp [hxeq]
    have hcardle : p.card ≤ 1 := by
      have hcle := Finset.card_le_card hsubp
      simpa using hcle
    omega
  · exact hlt

def pairIndex (p : Finset (Fin 13)) (hp : p.card = 2) : ℕ :=
  (loEndpoint p hp).val * 13 + (hiEndpoint p hp).val

theorem pairIndex_lt (p : Finset (Fin 13)) (hp : p.card = 2) :
    pairIndex p hp < 169 := by
  have hlt := loEndpoint_lt_hiEndpoint p hp
  have hhi : (hiEndpoint p hp).val < 13 := (hiEndpoint p hp).isLt
  have hlo : (loEndpoint p hp).val < 13 := (loEndpoint p hp).isLt
  change (loEndpoint p hp).val < (hiEndpoint p hp).val at hlt
  dsimp [pairIndex]
  omega

theorem pair_eq_lo_hi (p : Finset (Fin 13)) (hp : p.card = 2) :
    p = {loEndpoint p hp, hiEndpoint p hp} := by
  have hne : loEndpoint p hp ≠ hiEndpoint p hp :=
    ne_of_lt (loEndpoint_lt_hiEndpoint p hp)
  have hsub : ({loEndpoint p hp, hiEndpoint p hp} : Finset (Fin 13)) ⊆ p := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · exact Finset.min'_mem p _
    · exact Finset.max'_mem p _
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hp, Finset.card_pair hne])).symm

theorem pairIndex_inj_on_pairs
    {p q : Finset (Fin 13)} {hp : p.card = 2} {hq : q.card = 2}
    (h : pairIndex p hp = pairIndex q hq) : p = q := by
  have hltp := loEndpoint_lt_hiEndpoint p hp
  have hltq := loEndpoint_lt_hiEndpoint q hq
  change (loEndpoint p hp).val < (hiEndpoint p hp).val at hltp
  change (loEndpoint q hq).val < (hiEndpoint q hq).val at hltq
  have hboth : (loEndpoint p hp).val = (loEndpoint q hq).val ∧
      (hiEndpoint p hp).val = (hiEndpoint q hq).val := by
    dsimp [pairIndex] at h
    have hb1 : (hiEndpoint p hp).val < 13 := (hiEndpoint p hp).isLt
    have hb2 : (hiEndpoint q hq).val < 13 := (hiEndpoint q hq).isLt
    omega
  have hlo : loEndpoint p hp = loEndpoint q hq := Fin.ext hboth.1
  have hhi : hiEndpoint p hp = hiEndpoint q hq := Fin.ext hboth.2
  rw [pair_eq_lo_hi p hp, pair_eq_lo_hi q hq, hlo, hhi]


def pairIndexFin (p : Finset (Fin 13)) (hp : p.card = 2) : Fin 169 :=
  ⟨pairIndex p hp,pairIndex_lt p hp⟩

/-- Compact indices of all vertex pairs inside one block. -/
def pairIndexFinset (A : Finset (Fin 13)) : Finset (Fin 169) :=
  (A.powersetCard 2).attach.image fun p =>
    pairIndexFin p.1 (Finset.mem_powersetCard.mp p.2).2

/-- The compact pair-bit mask of one block. -/
def pairBitMask (A : Finset (Fin 13)) : ℕ :=
  E19AtomicMask.encode (pairIndexFinset A)

/-- Compact indices covered by a family. -/
def coveredPairIndexFinset (W : Finset (Finset (Fin 13))) : Finset (Fin 169) :=
  W.biUnion pairIndexFinset

/-- The compact bitstream `used` pair mask. -/
def coveredPairBitMask (W : Finset (Finset (Fin 13))) : ℕ :=
  E19AtomicMask.encode (coveredPairIndexFinset W)

theorem mem_pairIndexFinset_iff (A : Finset (Fin 13)) (z : Fin 169) :
    z ∈ pairIndexFinset A ↔
      ∃ p : Finset (Fin 13), ∃ hp : p.card = 2,
        p ∈ A.powersetCard 2 ∧ pairIndexFin p hp = z := by
  constructor
  · intro hz
    rw [pairIndexFinset] at hz
    obtain ⟨p,hpatt,hEq⟩ := Finset.mem_image.mp hz
    refine ⟨p.1,(Finset.mem_powersetCard.mp p.2).2,?_,hEq⟩
    exact p.2
  · rintro ⟨p,hp,hpA,rfl⟩
    rw [pairIndexFinset]
    apply Finset.mem_image.mpr
    have hpproof : (Finset.mem_powersetCard.mp hpA).2 = hp := rfl
    exact ⟨⟨p,hpA⟩,Finset.mem_attach _ _,rfl⟩

theorem disjoint_pairIndex_iff_disjoint_pairs
    (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) :
    Disjoint (pairIndexFinset B) (coveredPairIndexFinset W) ↔
      Disjoint (B.powersetCard 2) (E19PairDisjointLegality.coveredPairs W) := by
  constructor
  · intro hd
    rw [Finset.disjoint_left] at hd ⊢
    intro p hpB hpW
    have hpcard : p.card = 2 := (Finset.mem_powersetCard.mp hpB).2
    let z := pairIndexFin p hpcard
    have hzB : z ∈ pairIndexFinset B := by
      rw [mem_pairIndexFinset_iff]
      exact ⟨p,hpcard,hpB,rfl⟩
    have hzW : z ∈ coveredPairIndexFinset W := by
      rw [coveredPairIndexFinset, Finset.mem_biUnion]
      rw [E19PairDisjointLegality.coveredPairs, Finset.mem_biUnion] at hpW
      obtain ⟨U,hU,hpU⟩ := hpW
      refine ⟨U,hU,?_⟩
      rw [mem_pairIndexFinset_iff]
      exact ⟨p,hpcard,hpU,rfl⟩
    exact hd hzB hzW
  · intro hd
    rw [Finset.disjoint_left] at hd ⊢
    intro z hzB hzW
    rw [mem_pairIndexFinset_iff] at hzB
    obtain ⟨p,hp,hpB,hpz⟩ := hzB
    rw [coveredPairIndexFinset, Finset.mem_biUnion] at hzW
    obtain ⟨U,hU,hzU⟩ := hzW
    rw [mem_pairIndexFinset_iff] at hzU
    obtain ⟨q,hq,hqU,hqz⟩ := hzU
    have hpqidx : pairIndex p hp = pairIndex q hq := by
      have hfin : pairIndexFin p hp = pairIndexFin q hq := hpz.trans hqz.symm
      exact congrArg Fin.val hfin
    have hpq : p = q := pairIndex_inj_on_pairs hpqidx
    subst q
    have hpW : p ∈ E19PairDisjointLegality.coveredPairs W := by
      rw [E19PairDisjointLegality.coveredPairs, Finset.mem_biUnion]
      exact ⟨U,hU,hqU⟩
    exact hd hpB hpW

/-- Exact bit-level reflection: intersection of compact pair masks is zero iff the block is
pair-disjoint/linear against every member of the family. -/
theorem pairBitMask_disjoint_zero_iff_linear
    (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) :
    (pairBitMask B &&& coveredPairBitMask W) = 0 ↔
      ∀ U ∈ W, (B ∩ U).card ≤ 1 := by
  rw [← E19PairDisjointLegality.disjoint_coveredPairs_iff_linear W B]
  rw [← disjoint_pairIndex_iff_disjoint_pairs W B]
  dsimp [pairBitMask, coveredPairBitMask]
  rw [← E19AtomicMask.encode_inter]
  rw [E19AtomicMask.encode_eq_zero]
  exact (Finset.disjoint_iff_inter_eq_empty :
    Disjoint (pairIndexFinset B) (coveredPairIndexFinset W) ↔
      pairIndexFinset B ∩ coveredPairIndexFinset W = ∅).symm

#print axioms pairIndex_inj_on_pairs
#print axioms pairBitMask_disjoint_zero_iff_linear

/-- `encode` turns union of bit positions into bitwise OR. -/
theorem encode_union169 (A B : Finset (Fin 169)) :
    E19AtomicMask.encode (A ∪ B) =
      E19AtomicMask.encode A ||| E19AtomicMask.encode B := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or, Bool.or_eq_true, E19AtomicMask.testBit_encode_nat,
    E19AtomicMask.testBit_encode_nat, E19AtomicMask.testBit_encode_nat]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [Finset.mem_union] at hi
    rcases hi with hi | hi
    · exact Or.inl ⟨i,hi,rfl⟩
    · exact Or.inr ⟨i,hi,rfl⟩
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · exact ⟨i,Finset.mem_union_left B hi,rfl⟩
    · exact ⟨i,Finset.mem_union_right A hi,rfl⟩

/-- Adding one block ORs its pair bits into the accumulated covered-pair mask, exactly as the
bitstream verifier does imperatively. -/
theorem coveredPairBitMask_insert
    (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) (_hBW : B ∉ W) :
    coveredPairBitMask (insert B W) = pairBitMask B ||| coveredPairBitMask W := by
  dsimp [coveredPairBitMask, coveredPairIndexFinset]
  rw [Finset.biUnion_insert, encode_union169]
  rfl

#print axioms coveredPairBitMask_insert

end E19PairBitReflection
