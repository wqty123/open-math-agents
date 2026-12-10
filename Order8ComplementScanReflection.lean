import Order8ComplementScanFormat

/-!
# Semantic reflection for the complement-census scan validator

The scan state consists of a decided-edge mask and a decided-present-edge mask.  This file
proves that a valid tree yields an independent-six, five-cover, or canonical witness for every
max-degree-two completion of that partial state.
-/

namespace Order8ComplementBitmask

open Order8BitDFS
open Order8CriticalCensus

theorem pairList28_nodup : pairList28.Nodup := by decide

theorem pairAt_injective28 {p q : Nat} (hp : p < 28) (hq : q < 28)
    (h : pairAt p = pairAt q) : p = q := by
  have hpL : p < pairList28.length := by simpa [pairList28_length] using hp
  have hqL : q < pairList28.length := by simpa [pairList28_length] using hq
  have hget : pairList28.get ⟨p,hpL⟩ = pairList28.get ⟨q,hqL⟩ := by
    change pairList28[p] = pairList28[q]
    rw [← List.getD_eq_getElem pairList28 (0,1) hpL,
        ← List.getD_eq_getElem pairList28 (0,1) hqL]
    exact h
  have hinj := (List.nodup_iff_injective_get.mp pairList28_nodup) hget
  exact congrArg Fin.val hinj

theorem pairAt_sorted (p : Nat) (hp : p < 28) : (pairAt p).1 < (pairAt p).2 := by
  interval_cases p <;> decide

#print axioms pairAt_injective28
#print axioms pairAt_sorted

/-- Other endpoint of an incident edge position, as a vertex. -/
def otherEndpointFin (p v : Nat) : Fin 8 :=
  let uv := pairAt p
  if uv.1.val = v then uv.2 else uv.1

theorem endpointMatch_otherEndpoint (p v : Nat) (hv : v < 8)
    (hinc : incidentEdgePos p v = true) :
    endpointMatch (pairAt p) ⟨v,hv⟩ (otherEndpointFin p v) = true := by
  unfold incidentEdgePos at hinc
  let uv := pairAt p
  have hinc' : uv.1.val = v ∨ uv.2.val = v := by
    change ((uv.1.val == v) || (uv.2.val == v)) = true at hinc
    rw [Bool.or_eq_true] at hinc
    rcases hinc with h | h
    · exact Or.inl (eq_of_beq h)
    · exact Or.inr (eq_of_beq h)
  rcases hinc' with h1 | h2
  · have hu1 : uv.1 = ⟨v,hv⟩ := Fin.ext h1
    have hother : otherEndpointFin p v = uv.2 := by
      simp [otherEndpointFin, uv, h1]
    rw [hother]
    unfold endpointMatch
    simp [uv, hu1]
  · have hu2 : uv.2 = ⟨v,hv⟩ := Fin.ext h2
    by_cases h1 : uv.1.val = v
    · have hother : otherEndpointFin p v = uv.2 := by
        simp [otherEndpointFin, uv, h1]
      rw [hother]
      unfold endpointMatch
      have hu1 : uv.1 = ⟨v,hv⟩ := Fin.ext h1
      simp [uv, hu1, hu2]
    · have hother : otherEndpointFin p v = uv.1 := by
        simp [otherEndpointFin, uv, h1]
      rw [hother]
      unfold endpointMatch
      simp [uv, hu2]

theorem pair_eq_of_endpointMatch_same {uv uw : Fin 8 × Fin 8} {a b : Fin 8}
    (hsu : uv.1 < uv.2) (hsw : uw.1 < uw.2)
    (h1 : endpointMatch uv a b = true) (h2 : endpointMatch uw a b = true) :
    uv = uw := by
  unfold endpointMatch at h1 h2
  rw [Bool.or_eq_true] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [Bool.and_eq_true] at h1 h2
    obtain ⟨h1a,h1b⟩ := h1
    obtain ⟨h2a,h2b⟩ := h2
    have e1 : uv.1 = uw.1 := by rw [eq_of_beq h1a, eq_of_beq h2a]
    have e2 : uv.2 = uw.2 := by rw [eq_of_beq h1b, eq_of_beq h2b]
    exact Prod.ext e1 e2
  · rw [Bool.and_eq_true] at h1 h2
    obtain ⟨h1a,h1b⟩ := h1
    obtain ⟨h2a,h2b⟩ := h2
    have hlt : b < a := by
      have e1 : uw.1 = b := eq_of_beq h2a
      have e2 : uw.2 = a := eq_of_beq h2b
      rw [← e1, ← e2]
      exact hsw
    have hgt : a < b := by
      have e1 : uv.1 = a := eq_of_beq h1a
      have e2 : uv.2 = b := eq_of_beq h1b
      rw [← e1, ← e2]
      exact hsu
    exact False.elim ((lt_asymm hgt) hlt)
  · rw [Bool.and_eq_true] at h1 h2
    obtain ⟨h1a,h1b⟩ := h1
    obtain ⟨h2a,h2b⟩ := h2
    have hlt : b < a := by
      have e1 : uv.1 = b := eq_of_beq h1a
      have e2 : uv.2 = a := eq_of_beq h1b
      rw [← e1, ← e2]
      exact hsu
    have hgt : a < b := by
      have e1 : uw.1 = a := eq_of_beq h2a
      have e2 : uw.2 = b := eq_of_beq h2b
      rw [← e1, ← e2]
      exact hsw
    exact False.elim ((lt_asymm hgt) hlt)
  · rw [Bool.and_eq_true] at h1 h2
    obtain ⟨h1a,h1b⟩ := h1
    obtain ⟨h2a,h2b⟩ := h2
    have e1 : uv.1 = uw.1 := by rw [eq_of_beq h1a, eq_of_beq h2a]
    have e2 : uv.2 = uw.2 := by rw [eq_of_beq h1b, eq_of_beq h2b]
    exact Prod.ext e1 e2

#print axioms endpointMatch_otherEndpoint
#print axioms pair_eq_of_endpointMatch_same

instance decidableRelGraphOfMask (emask : Nat) : DecidableRel (graphOfMask emask).Adj := by
  intro u v
  unfold graphOfMask
  infer_instance

/-- Incident present-edge positions as a finite set. -/
def incidentPositionsMask (emask : Nat) (v : Nat) : Finset Nat :=
  ((List.range 28).filter fun p => emask.testBit p && incidentEdgePos p v).toFinset

theorem degreeMask_eq_card_incidentPositionsMask (emask v : Nat) :
    degreeMask emask v = (incidentPositionsMask emask v).card := by
  unfold degreeMask incidentPositionsMask
  rw [List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]

theorem mem_incidentPositionsMask (emask v p : Nat) :
    p ∈ incidentPositionsMask emask v ↔
      p < 28 ∧ emask.testBit p = true ∧ incidentEdgePos p v = true := by
  unfold incidentPositionsMask
  rw [List.mem_toFinset, List.mem_filter]
  constructor
  · intro h
    obtain ⟨hp,hbit⟩ := h
    rw [Bool.and_eq_true] at hbit
    exact ⟨List.mem_range.mp hp,hbit.1,hbit.2⟩
  · intro h
    refine ⟨List.mem_range.mpr h.1,?_⟩
    rw [Bool.and_eq_true]
    exact ⟨h.2.1,h.2.2⟩

theorem otherEndpoint_ne (p v : Nat) (hv : v < 8) (hp : p < 28)
    (hinc : incidentEdgePos p v = true) :
    otherEndpointFin p v ≠ ⟨v,hv⟩ := by
  unfold incidentEdgePos at hinc
  let uv := pairAt p
  have hs : uv.1 < uv.2 := by
    change (pairAt p).1 < (pairAt p).2
    exact pairAt_sorted p hp
  have hinc' : uv.1.val = v ∨ uv.2.val = v := by
    change ((uv.1.val == v) || (uv.2.val == v)) = true at hinc
    rw [Bool.or_eq_true] at hinc
    rcases hinc with h | h
    · exact Or.inl (eq_of_beq h)
    · exact Or.inr (eq_of_beq h)
  rcases hinc' with h1 | h2
  · have hother : otherEndpointFin p v = uv.2 := by
      simp [otherEndpointFin, uv, h1]
    rw [hother]
    intro heq
    have hu1 : uv.1 = ⟨v,hv⟩ := Fin.ext h1
    have heq12 : uv.1 = uv.2 := hu1.trans heq.symm
    rw [heq12] at hs
    exact lt_irrefl _ hs
  · by_cases h1 : uv.1.val = v
    · have hother : otherEndpointFin p v = uv.2 := by
        simp [otherEndpointFin, uv, h1]
      rw [hother]
      intro heq
      have hu2 : uv.2 = ⟨v,hv⟩ := Fin.ext h2
      have hu1 : uv.1 = ⟨v,hv⟩ := Fin.ext h1
      have heq12 : uv.1 = uv.2 := hu1.trans hu2.symm
      rw [heq12] at hs
      exact lt_irrefl _ hs
    · have hother : otherEndpointFin p v = uv.1 := by
        simp [otherEndpointFin, uv, h1]
      rw [hother]
      intro heq
      have hu2 : uv.2 = ⟨v,hv⟩ := Fin.ext h2
      have heq12 : uv.1 = uv.2 := heq.trans hu2.symm
      rw [heq12] at hs
      exact lt_irrefl _ hs

#print axioms degreeMask_eq_card_incidentPositionsMask
#print axioms otherEndpoint_ne

theorem otherEndpoint_mem_neighbor (emask p v : Nat) (hv : v < 8) (hp : p < 28)
    (hbit : emask.testBit p = true) (hinc : incidentEdgePos p v = true) :
    otherEndpointFin p v ∈ (graphOfMask emask).neighborFinset ⟨v,hv⟩ := by
  rw [SimpleGraph.mem_neighborFinset]
  have hm := endpointMatch_otherEndpoint p v hv hinc
  have hmadj : maskAdj emask ⟨v,hv⟩ (otherEndpointFin p v) = true := by
    unfold maskAdj
    rw [List.any_eq_true]
    refine ⟨p,List.mem_range.mpr hp,?_⟩
    simp [hbit,hm]
  constructor
  · exact fun heq => otherEndpoint_ne p v hv hp hinc heq.symm
  · exact hmadj

/-- Incident present positions inject into graph neighbors through their other endpoint. -/
theorem degreeMask_le_graph_degree (emask v : Nat) (hv : v < 8) :
    degreeMask emask v ≤ (graphOfMask emask).degree ⟨v,hv⟩ := by
  rw [degreeMask_eq_card_incidentPositionsMask, SimpleGraph.degree]
  apply Finset.card_le_card_of_injOn (fun p => otherEndpointFin p v)
  · intro p hp
    have hpdata := (mem_incidentPositionsMask emask v p).mp hp
    exact otherEndpoint_mem_neighbor emask p v hv hpdata.1 hpdata.2.1 hpdata.2.2
  · intro p hp q hq ho
    have hpdata := (mem_incidentPositionsMask emask v p).mp hp
    have hqdata := (mem_incidentPositionsMask emask v q).mp hq
    have hmatchp := endpointMatch_otherEndpoint p v hv hpdata.2.2
    have hmatchq := endpointMatch_otherEndpoint q v hv hqdata.2.2
    change otherEndpointFin p v = otherEndpointFin q v at ho
    rw [ho] at hmatchp
    have hpair : pairAt p = pairAt q :=
      pair_eq_of_endpointMatch_same (pairAt_sorted p hpdata.1) (pairAt_sorted q hqdata.1) hmatchp hmatchq
    exact pairAt_injective28 hpdata.1 hqdata.1 hpair

#print axioms otherEndpoint_mem_neighbor
#print axioms degreeMask_le_graph_degree

/-- A partial scan state agrees with a complete 28-edge mask. -/
def ScanStateConsistent (decided present full : Nat) : Prop :=
  (∀ p : Nat, present.testBit p = true → decided.testBit p = true) ∧
    (∀ p : Nat, p < 28 → decided.testBit p = true →
      present.testBit p = full.testBit p)

theorem scanStateConsistent_root (full : Nat) : ScanStateConsistent 0 0 full := by
  constructor
  · intro p hp
    simp at hp
  · intro p hp hd
    simp at hd

/-- Semantic outcome certified for a complete complement-edge mask. -/
def MaskScanOutcome (full : Nat) : Prop :=
  (∃ vm : Nat, independent6MaskOk full vm = true) ∨
    (∃ cms : List Nat, cover5MasksOk full cms = true) ∨
      (∃ perm : Nat, canonicalIsoMaskOk full perm = true)

theorem countP_le_of_imp (xs : List Nat) (f g : Nat → Bool)
    (himp : ∀ x ∈ xs, f x = true → g x = true) :
    xs.countP f ≤ xs.countP g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hrest : xs.countP f ≤ xs.countP g := by
        apply ih
        intro y hy hfy
        exact himp y (by simp [hy]) hfy
      rw [List.countP_cons, List.countP_cons]
      by_cases hx : f x = true
      · have hg : g x = true := himp x (by simp) hx
        simp [hx,hg]
        omega
      · by_cases hg : g x = true
        · simp [hx,hg]
          omega
        · simp [hx,hg]
          exact hrest

theorem degreeMask_mono {a b : Nat} (h : ∀ p < 28, a.testBit p = true → b.testBit p = true) (v : Nat) :
    degreeMask a v ≤ degreeMask b v := by
  unfold degreeMask
  apply countP_le_of_imp
  intro p hp ha
  have hp28 : p < 28 := List.mem_range.mp hp
  rw [Bool.and_eq_true] at ha
  obtain ⟨habit,hinc⟩ := ha
  have hbittrue : b.testBit p = true := h p hp28 habit
  rw [Bool.and_eq_true]
  exact ⟨hbittrue,hinc⟩

theorem scanState_subset_full {decided present full : Nat}
    (hcons : ScanStateConsistent decided present full) :
    ∀ p < 28, present.testBit p = true → full.testBit p = true := by
  intro p hp hpresent
  have hd := hcons.1 p hpresent
  have hagree := hcons.2 p hp hd
  rw [← hagree]
  exact hpresent

theorem independent6MaskOk_of_scanOk {decided present full vm : Nat}
    (hvalid : independent6ScanOk decided present vm = true)
    (hcons : ScanStateConsistent decided present full) :
    independent6MaskOk full vm = true := by
  unfold independent6ScanOk at hvalid
  rw [Bool.and_eq_true] at hvalid
  obtain ⟨hpc,hall⟩ := hvalid
  unfold independent6MaskOk
  rw [Bool.and_eq_true]
  constructor
  · exact hpc
  · rw [List.all_eq_true]
    intro p hp
    have hsp := (List.all_eq_true.mp hall) p hp
    unfold independentPairOk
    let uv := pairAt p
    by_cases hin : vm.testBit uv.1.val = true ∧ vm.testBit uv.2.val = true
    · have hss : (decided.testBit p && !present.testBit p) = true := by
        simpa [uv,hin.1,hin.2] using hsp
      rw [Bool.and_eq_true] at hss
      have hd : decided.testBit p = true := hss.1
      have hpfalse : present.testBit p = false := by
        have hn := hss.2
        cases hpv : present.testBit p <;> simp [hpv] at hn ⊢
      have hagree := hcons.2 p (List.mem_range.mp hp) hd
      have hffalse : full.testBit p = false := by
        rw [← hagree]
        exact hpfalse
      simp [uv,hin.1,hin.2,hffalse]
    · simp at hin
      cases h1 : vm.testBit uv.1.val <;> cases h2 : vm.testBit uv.2.val <;> simp [uv,h1,h2] at hin ⊢

#print axioms independent6MaskOk_of_scanOk

theorem cliqueMaskOk_mono {a b vm : Nat}
    (hbit : ∀ p < 28, a.testBit p = true → b.testBit p = true)
    (hvalid : cliqueMaskOk a vm = true) :
    cliqueMaskOk b vm = true := by
  unfold cliqueMaskOk at hvalid ⊢
  rw [List.all_eq_true] at hvalid ⊢
  intro p hp
  have hsp := hvalid p hp
  unfold cliquePairOk at hsp ⊢
  let uv := pairAt p
  by_cases hin : vm.testBit uv.1.val = true ∧ vm.testBit uv.2.val = true
  · have ha : a.testBit p = true := by
      simpa [uv,hin.1,hin.2] using hsp
    have hb := hbit p (List.mem_range.mp hp) ha
    simp [uv,hin.1,hin.2,hb]
  · simp at hin
    cases h1 : vm.testBit uv.1.val <;> cases h2 : vm.testBit uv.2.val <;> simp [uv,h1,h2] at hin ⊢

#print axioms cliqueMaskOk_mono

theorem cover5MasksOk_mono {a b : Nat} {cms : List Nat}
    (hbit : ∀ p < 28, a.testBit p = true → b.testBit p = true)
    (hvalid : cover5MasksOk a cms = true) :
    cover5MasksOk b cms = true := by
  unfold cover5MasksOk at hvalid ⊢
  rw [Bool.and_eq_true] at hvalid ⊢
  obtain ⟨hrest,hcover⟩ := hvalid
  rw [Bool.and_eq_true] at hrest
  obtain ⟨hlen,hcliques⟩ := hrest
  refine ⟨?_,hcover⟩
  rw [Bool.and_eq_true]
  constructor
  · exact hlen
  · rw [List.all_eq_true] at hcliques ⊢
    intro cm hcm
    exact cliqueMaskOk_mono hbit (hcliques cm hcm)

#print axioms cover5MasksOk_mono

theorem cover5MasksOk_of_present {decided present full : Nat} {cms : List Nat}
    (hvalid : cover5MasksOk present cms = true)
    (hcons : ScanStateConsistent decided present full) :
    cover5MasksOk full cms = true := by
  exact cover5MasksOk_mono (scanState_subset_full hcons) hvalid

#print axioms cover5MasksOk_of_present


theorem scanStateConsistent_step_absent {decided present full : Nat} {e : Nat}
    (hcons : ScanStateConsistent decided present full)
    (hundec : decided.testBit e = false)
    (hfull : full.testBit e = false) :
    ScanStateConsistent (decided ||| (1 <<< e)) present full := by
  constructor
  · intro p hp
    have hd := hcons.1 p hp
    rw [Nat.testBit_lor, hd]
    simp
  · intro p hp hd2
    by_cases hpe : e = p
    · subst p
      have hpresentfalse : present.testBit e = false := by
        cases hpv : present.testBit e
        · rfl
        · have hdtrue := hcons.1 e hpv
          rw [hdtrue] at hundec
          contradiction
      rw [hpresentfalse, hfull]
    · have hnewfalse : (1 <<< e).testBit p = false := by
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
        simp [hpe]
      have hdold : decided.testBit p = true := by
        rw [Nat.testBit_lor, hnewfalse] at hd2
        simp at hd2
        exact hd2
      exact hcons.2 p hp hdold

#print axioms scanStateConsistent_step_absent

theorem scanStateConsistent_step_present {decided present full : Nat} {e : Nat}
    (hcons : ScanStateConsistent decided present full)
    (hfull : full.testBit e = true) :
    ScanStateConsistent (decided ||| (1 <<< e)) (present ||| (1 <<< e)) full := by
  constructor
  · intro p hp2
    rw [Nat.testBit_lor] at hp2
    rw [Bool.or_eq_true] at hp2
    rcases hp2 with hpold | hpnew
    · have hd := hcons.1 p hpold
      rw [Nat.testBit_lor, hd]
      simp
    · rw [Nat.testBit_lor, hpnew]
      simp
  · intro p hp hd2
    by_cases hpe : e = p
    · subst p
      have hpnew : (present ||| (1 <<< e)).testBit e = true := by
        rw [Nat.testBit_lor, Nat.one_shiftLeft, Nat.testBit_two_pow]
        simp
      rw [hpnew, hfull]
    · have hnewfalse : (1 <<< e).testBit p = false := by
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
        simp [hpe]
      have hdold : decided.testBit p = true := by
        rw [Nat.testBit_lor, hnewfalse] at hd2
        simp at hd2
        exact hd2
      have hpold : (present ||| (1 <<< e)).testBit p = present.testBit p := by
        rw [Nat.testBit_lor, hnewfalse]
        simp
      rw [hpold]
      exact hcons.2 p hp hdold

#print axioms scanStateConsistent_step_present

theorem list_all_congr_of_mem (l : List Nat) (f g : Nat → Bool)
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx : f x = g x := h x (by simp)
      have hrest : xs.all f = xs.all g := by
        apply ih
        intro y hy
        exact h y (by simp [hy])
      simp [hx,hrest]

theorem fullDecided_testBit (p : Nat) (hp : p < 28) :
    fullDecided.testBit p = true := by
  unfold fullDecided
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp [hp]

theorem scanState_bit_eq_of_decided_full {decided present full : Nat}
    (hcons : ScanStateConsistent decided present full)
    (hdec : decided = fullDecided) :
    ∀ p < 28, present.testBit p = full.testBit p := by
  intro p hp
  apply hcons.2 p hp
  rw [hdec]
  exact fullDecided_testBit p hp

theorem canonicalIsoMaskOk_congr {a b perm : Nat}
    (hbit : ∀ p < 28, a.testBit p = b.testBit p) :
    canonicalIsoMaskOk a perm = canonicalIsoMaskOk b perm := by
  unfold canonicalIsoMaskOk
  have hall :
      ((List.range 28).all fun p =>
        let uv := pairAt p
        a.testBit p == canonicalComplementAdj (permFin perm uv.1) (permFin perm uv.2)) =
      ((List.range 28).all fun p =>
        let uv := pairAt p
        b.testBit p == canonicalComplementAdj (permFin perm uv.1) (permFin perm uv.2)) := by
    apply list_all_congr_of_mem
    intro p hp
    have hp28 : p < 28 := List.mem_range.mp hp
    have hb := hbit p hp28
    cases ha : a.testBit p <;> cases hbv : b.testBit p <;> simp [ha,hbv] at hb ⊢
  rw [hall]

theorem canonicalIsoMaskOk_of_decided_full {decided present full perm : Nat}
    (hvalid : canonicalIsoMaskOk present perm = true)
    (hcons : ScanStateConsistent decided present full)
    (hdec : decided = fullDecided) :
    canonicalIsoMaskOk full perm = true := by
  rw [← canonicalIsoMaskOk_congr (scanState_bit_eq_of_decided_full hcons hdec)]
  exact hvalid

#print axioms canonicalIsoMaskOk_congr
#print axioms canonicalIsoMaskOk_of_decided_full

theorem maskScanOutcome_of_validCNode :
    ∀ fuel decided present node,
      validCNode fuel decided present node = true →
      ∀ full, ScanStateConsistent decided present full →
        (∀ v : Nat, v < 8 → degreeMask full v ≤ 2) →
        MaskScanOutcome full := by
  intro fuel
  induction fuel with
  | zero =>
      intro decided present node hvalid full hcons hmax
      simp [validCNode] at hvalid
  | succ fuel ih =>
      intro decided present node hvalid full hcons hmax
      cases node with
      | invalid =>
          simp [validCNode] at hvalid
          rcases hvalid with ⟨v,hvrange,hlt⟩
          have hle : degreeMask present v ≤ degreeMask full v :=
            degreeMask_mono (scanState_subset_full hcons) v
          have hcap := hmax v hvrange
          omega
      | independent vm =>
          simp [validCNode] at hvalid
          exact Or.inl ⟨vm, independent6MaskOk_of_scanOk hvalid hcons⟩
      | cover c0 c1 c2 c3 c4 =>
          simp [validCNode] at hvalid
          exact Or.inr (Or.inl ⟨[c0,c1,c2,c3,c4],
            cover5MasksOk_of_present hvalid hcons⟩)
      | canonical perm =>
          simp [validCNode] at hvalid
          obtain ⟨hdec,hcanon⟩ := hvalid
          exact Or.inr (Or.inr ⟨perm,
            canonicalIsoMaskOk_of_decided_full hcanon hcons hdec⟩)
      | branch e absent childPresent =>
          simp [validCNode] at hvalid
          obtain ⟨hcond,hvalid⟩ := hvalid
          obtain ⟨helt,hundec⟩ := hcond
          obtain ⟨habs,hpres⟩ := hvalid
          cases hbit : full.testBit e
          · exact ih (decided ||| (1 <<< e)) present absent habs full
              (scanStateConsistent_step_absent hcons hundec hbit) hmax
          · exact ih (decided ||| (1 <<< e)) (present ||| (1 <<< e)) childPresent hpres full
              (scanStateConsistent_step_present hcons hbit) hmax

#print axioms maskScanOutcome_of_validCNode

/-- Propositional form of the three-way census outcome; sufficient because downstream uses
only produce `False` or geometric obstructions. -/
def CriticalComplementOutcomeProp (G : SimpleGraph (Fin 8)) : Prop :=
  (∃ S : Finset (Fin 8), S.card = 6 ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ Gᶜ.Adj u v)) ∨
    (∃ C : Fin 5 → Finset (Fin 8),
      (∀ v : Fin 8, ∃ i : Fin 5, v ∈ C i) ∧
      (∀ i : Fin 5, ∀ u ∈ C i, ∀ v ∈ C i, u ≠ v → Gᶜ.Adj u v)) ∨
      (∃ π : Fin 8 ≃ Fin 8, ∀ i j : Fin 8, i ≠ j →
        (Gᶜ.Adj i j ↔ canonicalComplementAdj (π i) (π j) = true))

/-- Transport a reflected mask outcome into the propositional three-way census outcome. -/
theorem criticalOutcomeProp_of_maskScanOutcome
    (G : SimpleGraph (Fin 8)) (full : Nat)
    (hmask : ∀ u v : Fin 8, (graphOfMask full).Adj u v ↔ Gᶜ.Adj u v)
    (hout : MaskScanOutcome full) :
    CriticalComplementOutcomeProp G := by
  rcases hout with hindep | hcover | hcanonical
  · rcases hindep with ⟨vm,hvm⟩
    have h := independent6MaskOk_sound full vm hvm
    refine Or.inl ⟨finsetOfMask8 vm,h.1,?_⟩
    intro u hu v hv hne
    exact fun hgc => h.2 u hu v hv hne ((hmask u v).mpr hgc)
  · rcases hcover with ⟨cms,hcms⟩
    have h := cover5MasksOk_sound full cms hcms
    refine Or.inr (Or.inl ⟨finsetCoverOfMaskList cms,h.1,?_⟩)
    intro i u hu v hv hne
    exact (hmask u v).mp (h.2 i u hu v hv hne)
  · rcases hcanonical with ⟨perm,hperm⟩
    have hex := canonicalIsoMaskOk_sound full perm hperm
    rcases hex with ⟨π,hπ⟩
    refine Or.inr (Or.inr ⟨π,?_⟩)
    intro i j hne
    exact (hmask i j).symm.trans (hπ i j hne)

#print axioms criticalOutcomeProp_of_maskScanOutcome

/-- Pointwise adjacency equivalence determines vertex degrees on `Fin 8`. -/
theorem degree_eq_of_adj_iff {G H : SimpleGraph (Fin 8)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : ∀ u v : Fin 8, G.Adj u v ↔ H.Adj u v) (v : Fin 8) :
    G.degree v = H.degree v := by
  rw [SimpleGraph.degree, SimpleGraph.degree]
  congr 1
  ext w
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
  exact h v w

/-- Graph degree cap transferred to the scan-side incident-position count. -/
theorem degreeMask_le_two_of_mask_degree {G : SimpleGraph (Fin 8)} [DecidableRel G.Adj]
    (full : Nat)
    (hmask : ∀ u v : Fin 8, (graphOfMask full).Adj u v ↔ G.Adj u v)
    (hdeg : ∀ v : Fin 8, G.degree v ≤ 2) :
    ∀ v : Nat, v < 8 → degreeMask full v ≤ 2 := by
  intro v hv
  have hvfin : (⟨v,hv⟩ : Fin 8) = ⟨v,hv⟩ := rfl
  calc degreeMask full v ≤ (graphOfMask full).degree ⟨v,hv⟩ :=
        degreeMask_le_graph_degree full v hv
    _ = G.degree ⟨v,hv⟩ := degree_eq_of_adj_iff hmask ⟨v,hv⟩
    _ ≤ 2 := hdeg ⟨v,hv⟩

#print axioms degree_eq_of_adj_iff
#print axioms degreeMask_le_two_of_mask_degree

/-- Root-level semantic soundness of a valid complement scan certificate tree. -/
theorem criticalOutcomeProp_of_validCNode_root
    (G : SimpleGraph (Fin 8)) (full : Nat) (node : CNode) (fuel : Nat)
    (hvalid : validCNode fuel 0 0 node = true)
    (hmask : ∀ u v : Fin 8, (graphOfMask full).Adj u v ↔ Gᶜ.Adj u v)
    (hmaxmask : ∀ v : Nat, v < 8 → degreeMask full v ≤ 2) :
    CriticalComplementOutcomeProp G := by
  exact criticalOutcomeProp_of_maskScanOutcome G full hmask
    (maskScanOutcome_of_validCNode fuel 0 0 node hvalid full
      (scanStateConsistent_root full) hmaxmask)

#print axioms criticalOutcomeProp_of_validCNode_root

end Order8ComplementBitmask
