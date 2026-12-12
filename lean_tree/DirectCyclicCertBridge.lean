import E19m.Bridge

/-!
Direct cyclic certificates validate big-line/implicit-pair collisions explicitly.
This file proves that the direct condition implies the older modular safety checker,
so the existing `modCertOK → Colored` chain can be reused unchanged.
-/

namespace E19Atomic

/-- Direct per-large-line safety against every uncovered modular pair. -/
def largeModPairCert (n : Nat) (blocks : List Nat) (packed : Nat) : Bool :=
  blocks.zipIdx.all fun bp =>
    (pairIndices n).all fun ij =>
      let p := (1 <<< ij.1) ||| (1 <<< ij.2)
      !(fits blocks p) ||
        decide ((bp.1 &&& p) = 0) ||
        decide (pos packed bp.2 ≠ (ij.1 + ij.2) % n)

end E19Atomic

namespace DirectCyclicCertBridge

open E19Atomic E19AtomicMask

theorem add_mod_of_inverse_endpoint {n c x z : Nat} (hc : c < n) (hx : x < n)
    (hz : z = (c + n - x) % n) :
    (x + z) % n = c := by
  by_cases hlt : c + n - x < n
  · have hzval : z = c + n - x := by
      rw [hz, Nat.mod_eq_of_lt hlt]
    have hsum : x + z = c + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  · have hge : n ≤ c + n - x := by omega
    have hmod : (c + n - x) % n = c + n - x - n := by
      rw [Nat.mod_eq_sub_mod hge]
      exact Nat.mod_eq_of_lt (by omega)
    have hzval : z = c + n - x - n := by omega
    have hsum : x + z = c := by omega
    rw [hsum, Nat.mod_eq_of_lt hc]

theorem pair_inter_nonzero_of_left_mem {bp x z : Nat}
    (hbit : bp.testBit x = true) :
    (bp &&& ((1 <<< x) ||| (1 <<< z))) ≠ 0 := by
  intro hzero
  have ht := congrArg (fun q : Nat => q.testBit x) hzero
  rw [Nat.testBit_and] at ht
  have hp : (((1 <<< x) ||| (1 <<< z)).testBit x) = true :=
    pairMask_bit.mpr (Or.inl rfl)
  simp [hbit, hp] at ht

theorem direct_pair_case {n : Nat} {blocks : List Nat} {packed i j c : Nat} {bp : Nat × Nat}
    (hdirect : largeModPairCert n blocks packed = true)
    (hbp : bp ∈ blocks.zipIdx)
    (hij : i < j) (hjn : j < n)
    (hfit : fits blocks ((1 <<< i) ||| (1 <<< j)) = true)
    (hinter : (bp.1 &&& ((1 <<< i) ||| (1 <<< j))) ≠ 0)
    (hsum : (i + j) % n = c)
    (hcpos : pos packed bp.2 = c) : False := by
  simp only [largeModPairCert, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hdirect
  have hmempair : (i,j) ∈ pairIndices n := mem_pairIndices.mpr ⟨hij,hjn⟩
  have hcase := hdirect bp hbp (i,j) hmempair
  rcases hcase with hleft | hneq
  · rcases hleft with hbadfit | hzero
    · exact (by rw [hfit] at hbadfit; contradiction)
    · exact hinter hzero
  · exact hneq (hcpos.trans hsum.symm)

theorem noLargeModCert_empty_of_largeModPairCert {n : Nat} {blocks : List Nat} {packed : Nat}
    (hcolors : largeColorsCert n blocks packed = true)
    (hdirect : largeModPairCert n blocks packed = true) :
    noLargeModCert n blocks packed [] = true := by
  simp only [noLargeModCert, List.all_eq_true, List.mem_range]
  intro bp hbp x hx
  by_cases hbit : bp.1.testBit x = true
  swap
  · simp [hbit]
  · by_cases hzx : ((pos packed bp.2 + n - x) % n) = x
    · simp [hbit, hzx]
    · by_cases hfit : fits blocks ((1 <<< x) ||| (1 <<< ((pos packed bp.2 + n - x) % n))) = true
      swap
      · simp [hbit, hzx, hfit]
      · exfalso
        let c := pos packed bp.2
        let z := (c + n - x) % n
        have hc : c < n := largeColorsCert_sound hcolors bp hbp
        have hsumxz : (x + z) % n = c :=
          add_mod_of_inverse_endpoint hc hx rfl
        have hinterxz : (bp.1 &&& ((1 <<< x) ||| (1 <<< z))) ≠ 0 :=
          pair_inter_nonzero_of_left_mem hbit
        by_cases hxz : x < z
        · exact direct_pair_case hdirect hbp hxz (Nat.mod_lt _ (by omega)) hfit hinterxz hsumxz rfl
        · have hzxlt : z < x := by
            have hne : z ≠ x := hzx
            omega
          have hpcomm : ((1 <<< z) ||| (1 <<< x)) = ((1 <<< x) ||| (1 <<< z)) := Nat.or_comm _ _
          have hfitzx : fits blocks ((1 <<< z) ||| (1 <<< x)) = true := by
            rwa [hpcomm]
          have hinterzx : (bp.1 &&& ((1 <<< z) ||| (1 <<< x))) ≠ 0 := by
            rwa [hpcomm]
          have hsumzx : (z + x) % n = c := by
            rw [Nat.add_comm z x]
            exact hsumxz
          exact direct_pair_case hdirect hbp hzxlt hx hfitzx hinterzx hsumzx rfl

#print axioms noLargeModCert_empty_of_largeModPairCert

end DirectCyclicCertBridge

namespace E19Atomic

/-- Complete compact cyclic certificate: valid big colors, pairwise proper big lines,
and direct safety against uncovered round-robin implicit pairs. -/
def directCyclicCertOK (n : Nat) (blocks : List Nat) (packed : Nat) : Bool :=
  largeColorsCert n blocks packed && largeCert blocks packed &&
    largeModPairCert n blocks packed

end E19Atomic

namespace DirectCyclicCertBridge

open E19Atomic E19AtomicMask

theorem modCertOK_empty_of_directCyclicCertOK {n : Nat} {blocks : List Nat} {packed : Nat}
    (h : directCyclicCertOK n blocks packed = true) :
    modCertOK n blocks packed [] = true := by
  simp only [directCyclicCertOK, Bool.and_eq_true] at h
  obtain ⟨⟨hcolors,hlarge⟩,hdirect⟩ := h
  have hnolm := noLargeModCert_empty_of_largeModPairCert hcolors hdirect
  simp [modCertOK, ovBasicCert, ovLargeCert, ovPairCert, noOvModCert, allPairsBool, hcolors, hlarge, hnolm]

theorem colored_of_directCyclicCertOK {n : Nat} (hn : 0 < n) {blocks : List Nat} {packed : Nat}
    (hb : blocks.all (· < 2^n) = true)
    (h : directCyclicCertOK n blocks packed = true) :
    Colored (blocks.toFinset.image (decode n)) := by
  have hmod := modCertOK_empty_of_directCyclicCertOK h
  exact row_colored_groups hn blocks (groupsMod n blocks packed []) hb
    (modCert_colorOK hmod)

#print axioms modCertOK_empty_of_directCyclicCertOK
#print axioms colored_of_directCyclicCertOK

end DirectCyclicCertBridge
