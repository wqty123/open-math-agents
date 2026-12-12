import E19m.LowcliquePairColumnCert
import E19m.LowcliquePairColumnSmall
import E19m.LowcliqueLegalCompute
import E19m.Sat

open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
open E19LowcliqueCandidateTableCert E19LowcliquePairColumnCert E19LowcliquePairColumnSmall E19LowcliqueLegalCompute

namespace E19LowcliqueConflictReflection

theorem mem_pairList_iff {u v : Nat} :
    (u,v) ∈ pairList ↔ u < 13 ∧ u < v ∧ v < 13 := by
  constructor
  · intro h
    unfold pairList at h
    rw [List.mem_flatMap] at h
    obtain ⟨u', hu', hm⟩ := h
    rw [List.mem_map] at hm
    obtain ⟨v', hv', hp⟩ := hm
    cases hp
    rw [List.mem_filter] at hv'
    obtain ⟨hvrange, huv⟩ := hv'
    have hu13 : u < 13 := List.mem_range.mp hu'
    have hv13 : v < 13 := List.mem_range.mp hvrange
    exact ⟨hu13, of_decide_eq_true huv, hv13⟩
  · rintro ⟨hu,huv,hv⟩
    exact mem_pairList hu huv hv

/-- Reflection-friendly conflict mask.  The executable primitive tables are shared with
the computation-only module, but the recursors stay local so the semantic proofs can
unfold them directly. -/
def conflictPairs (b : Nat) : List (Nat × Nat) :=
  pairListFast.filter fun p => b.testBit p.1 && b.testBit p.2

def orPairColumns (ps : List (Nat × Nat)) : Nat :=
  ps.foldr (fun p acc => acc ||| pairColSmallById (pairId p.1 p.2)) 0

def conflictBlockR (b : Nat) : Nat := orPairColumns (conflictPairs b)

theorem testBit_orPairColumns (ps : List (Nat × Nat)) (i : Nat) :
    (orPairColumns ps).testBit i = true ↔
      ∃ p ∈ ps, (pairColSmallById (pairId p.1 p.2)).testBit i = true := by
  induction ps with
  | nil => simp [orPairColumns]
  | cons p ps ih =>
      unfold orPairColumns
      rw [List.foldr_cons]
      rw [Nat.testBit_or, Bool.or_eq_true_iff]
      constructor
      · intro h
        cases h with
        | inl hr =>
            obtain ⟨q,hq,hbit⟩ := ih.mp hr
            exact ⟨q, by simp [hq], hbit⟩
        | inr hp => exact ⟨p, by simp, hp⟩
      · intro h
        obtain ⟨q,hq,hbit⟩ := h
        simp at hq
        cases hq with
        | inl hqp =>
            subst hqp
            exact Or.inr hbit
        | inr hqmem => exact Or.inl (ih.mpr ⟨q,hqmem,hbit⟩)


theorem decode_and13_local (a b : Nat) :
    decode 13 (a &&& b) = decode 13 a ∩ decode 13 b := by
  ext i
  simp [decode, Nat.testBit_and]

/-- Exactly the finite-bit bridge needed by legality: intersection size at least two
iff there is an ordered pair of vertices shared by both masks. -/
theorem two_le_popc_and_iff (a c : Nat) :
    2 ≤ popc (a &&& c) ↔
      ∃ u v : Nat, u < 13 ∧ u < v ∧ v < 13 ∧
        a.testBit u = true ∧ a.testBit v = true ∧
        c.testBit u = true ∧ c.testBit v = true := by
  rw [← card_decode (a &&& c), decode_and13_local]
  constructor
  · intro hcard
    have hlt : 1 < (decode 13 a ∩ decode 13 c).card := by omega
    rw [Finset.one_lt_card_iff] at hlt
    obtain ⟨x,y,hx,hy,hne⟩ := hlt
    have hxa : a.testBit x.val = true := by
      have : x ∈ decode 13 a := Finset.mem_inter.mp hx |>.1
      simpa [decode] using this
    have hxc : c.testBit x.val = true := by
      have : x ∈ decode 13 c := Finset.mem_inter.mp hx |>.2
      simpa [decode] using this
    have hya : a.testBit y.val = true := by
      have : y ∈ decode 13 a := Finset.mem_inter.mp hy |>.1
      simpa [decode] using this
    have hyc : c.testBit y.val = true := by
      have : y ∈ decode 13 c := Finset.mem_inter.mp hy |>.2
      simpa [decode] using this
    have hneval : x.val ≠ y.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hneval with hxy | hyx
    · exact ⟨x.val,y.val,x.isLt,hxy,y.isLt,hxa,hya,hxc,hyc⟩
    · exact ⟨y.val,x.val,y.isLt,hyx,x.isLt,hya,hxa,hyc,hxc⟩
  · intro h
    obtain ⟨u,v,hu,huv,hv,hau,hav,hcu,hcv⟩ := h
    let x : Fin 13 := ⟨u,hu⟩
    let y : Fin 13 := ⟨v,hv⟩
    have hx : x ∈ decode 13 a ∩ decode 13 c := by
      rw [Finset.mem_inter]
      constructor <;> simp [decode, x, hau, hcu]
    have hy : y ∈ decode 13 a ∩ decode 13 c := by
      rw [Finset.mem_inter]
      constructor <;> simp [decode, y, hav, hcv]
    have hne : x ≠ y := by
      intro hxy
      have : u = v := congrArg Fin.val hxy
      omega
    have hlt : 1 < (decode 13 a ∩ decode 13 c).card := by
      rw [Finset.one_lt_card_iff]
      exact ⟨x,y,hx,hy,hne⟩
    omega

/-- Bitwise semantics of the reflection-friendly conflict mask. -/
theorem testBit_conflictBlockR {b i : Nat} (hi : i < ncand35) :
    (conflictBlockR b).testBit i = true ↔
      ∃ u v : Nat, u < 13 ∧ u < v ∧ v < 13 ∧
        b.testBit u = true ∧ b.testBit v = true ∧
        (candAt i).testBit u = true ∧ (candAt i).testBit v = true := by
  unfold conflictBlockR conflictPairs
  rw [testBit_orPairColumns]
  constructor
  · intro h
    obtain ⟨p,hpf,hpc⟩ := h
    rw [List.mem_filter] at hpf
    obtain ⟨hp,hbbits⟩ := hpf
    have hv := mem_pairList_iff.mp hp
    have hb12 : b.testBit p.1 = true ∧ b.testBit p.2 = true := by
      simpa using hbbits
    have hc := pairColSmall_correct hv.1 hv.2.1 hv.2.2 hi
    have hboth : ((candAt i).testBit p.1 && (candAt i).testBit p.2) = true := hc ▸ hpc
    simp only [Bool.and_eq_true] at hboth
    exact ⟨p.1,p.2,hv.1,hv.2.1,hv.2.2,hb12.1,hb12.2,hboth.1,hboth.2⟩
  · intro h
    obtain ⟨u,v,hu,huv,hv,hbu,hbv,hcu,hcv⟩ := h
    have hpmem : (u,v) ∈ pairList := mem_pairList hu huv hv
    have hpfilter : (u,v) ∈ pairList.filter (fun p => b.testBit p.1 && b.testBit p.2) := by
      rw [List.mem_filter]
      exact ⟨hpmem, by simp [hbu,hbv]⟩
    have hpc := pairColSmall_correct hu huv hv hi
    have hboth : ((candAt i).testBit u && (candAt i).testBit v) = true := by
      change ((candAt i).testBit u && (candAt i).testBit v) = true
      simp [hcu,hcv]
    have hbit : (pairColSmallById (pairId u v)).testBit i = true := hpc.symm ▸ hboth
    exact ⟨(u,v), hpfilter, hbit⟩

/-- Executable conflict-bit membership exactly captures intersection size at least two. -/
theorem testBit_conflictBlockR_iff_two_le_popc {b i : Nat} (hi : i < ncand35) :
    (conflictBlockR b).testBit i = true ↔ 2 ≤ popc (b &&& candAt i) := by
  rw [testBit_conflictBlockR hi]
  exact (two_le_popc_and_iff b (candAt i)).symm

#print axioms testBit_conflictBlockR
#print axioms testBit_conflictBlockR_iff_two_le_popc

end E19LowcliqueConflictReflection
