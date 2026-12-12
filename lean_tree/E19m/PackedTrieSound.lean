import Mathlib
import E19m.PackedStatic

open E19PackedStatic

namespace E19PackedTrieSound

/-- Positive inversion for the packed binary search: if it returns a non-sentinel
target, that target really came from an entry in the searched interval with the
requested digit.  No sortedness invariant is needed for this soundness direction. -/
theorem searchStep_sound (entries base d : ℕ) : ∀ fuel lo hi,
    searchStep entries base fuel lo hi d ≠ 65535 →
    ∃ i, lo ≤ i ∧ i < hi ∧
      digitE (bits entries ((base+i)*24) 24) = d ∧
      searchStep entries base fuel lo hi d = targetE (bits entries ((base+i)*24) 24)
  | 0, lo, hi, h => by
    unfold searchStep at h
    by_cases hle : hi ≤ lo
    · simp [hle] at h
    · rw [if_neg hle] at h
      by_cases hd : Nat.land (bits entries ((base+lo)*24) 24) 1023 = d
      · rw [if_pos hd] at h
        refine ⟨lo, Nat.le_refl lo, by omega, hd, ?_⟩
        conv_lhs => rw [searchStep]
        rw [if_neg hle, if_pos hd]
        rfl
      · rw [if_neg hd] at h
        simp at h
  | fuel+1, lo, hi, h => by
    unfold searchStep at h
    by_cases hle : hi ≤ lo
    · simp [hle] at h
    · rw [if_neg hle] at h
      let mid := (lo+hi)/2
      let ent := bits entries ((base+mid)*24) 24
      have hmidlo : lo ≤ mid := by omega
      have hmidhi : mid < hi := by omega
      by_cases hd : Nat.land ent 1023 = d
      · rw [if_pos hd] at h
        refine ⟨mid, hmidlo, hmidhi, hd, ?_⟩
        conv_lhs => rw [searchStep]
        rw [if_neg hle, if_pos hd]
        rfl
      · rw [if_neg hd] at h
        by_cases hlt : d < Nat.land ent 1023
        · rw [if_pos hlt] at h
          obtain ⟨i, hlo, hhi, hdig, hres⟩ := searchStep_sound entries base d fuel lo mid h
          refine ⟨i, hlo, by omega, hdig, ?_⟩
          have hEq : searchStep entries base (fuel+1) lo hi d = searchStep entries base fuel lo mid d := by
            conv_lhs => rw [searchStep]
            rw [if_neg hle, if_neg hd, if_pos hlt]
          exact hEq.trans hres
        · rw [if_neg hlt] at h
          obtain ⟨i, hlo, hhi, hdig, hres⟩ := searchStep_sound entries base d fuel (mid+1) hi h
          refine ⟨i, by omega, hhi, hdig, ?_⟩
          have hEq : searchStep entries base (fuel+1) lo hi d = searchStep entries base fuel (mid+1) hi d := by
            conv_lhs => rw [searchStep]
            rw [if_neg hle, if_neg hd, if_neg hlt]
          exact hEq.trans hres

/-- Positive inversion for sorted inverse-candidate lookup.  No sortedness
invariant is needed for this direction. -/
theorem lookupCandStep_sound (candT len mask : ℕ) : ∀ fuel lo hi,
    lookupCandStep candT len mask fuel lo hi ≠ 1023 →
    ∃ i, lo ≤ i ∧ i < hi ∧
      Nat.land (bits candT (i*24) 24) 8191 = mask ∧
      lookupCandStep candT len mask fuel lo hi = bits candT (i*24) 24 >>> 13
  | 0, lo, hi, h => by
    unfold lookupCandStep at h
    by_cases hle : hi ≤ lo
    · simp [hle] at h
    · rw [if_neg hle] at h
      by_cases hd : Nat.land (bits candT (lo*24) 24) 8191 = mask
      · rw [if_pos hd] at h
        refine ⟨lo, Nat.le_refl lo, by omega, hd, ?_⟩
        conv_lhs => rw [lookupCandStep]
        rw [if_neg hle, if_pos hd]
      · rw [if_neg hd] at h
        simp at h
  | fuel+1, lo, hi, h => by
    unfold lookupCandStep at h
    by_cases hle : hi ≤ lo
    · simp [hle] at h
    · rw [if_neg hle] at h
      let mid := (lo+hi)/2
      let ent := bits candT (mid*24) 24
      have hmidlo : lo ≤ mid := by omega
      have hmidhi : mid < hi := by omega
      by_cases hd : Nat.land ent 8191 = mask
      · rw [if_pos hd] at h
        refine ⟨mid, hmidlo, hmidhi, hd, ?_⟩
        conv_lhs => rw [lookupCandStep]
        rw [if_neg hle, if_pos hd]
      · rw [if_neg hd] at h
        by_cases hlt : mask < Nat.land ent 8191
        · rw [if_pos hlt] at h
          obtain ⟨i, hlo, hhi, hdig, hres⟩ := lookupCandStep_sound candT len mask fuel lo mid h
          refine ⟨i, hlo, by omega, hdig, ?_⟩
          have hEq : lookupCandStep candT len mask (fuel+1) lo hi = lookupCandStep candT len mask fuel lo mid := by
            conv_lhs => rw [lookupCandStep]
            rw [if_neg hle, if_neg hd, if_pos hlt]
          exact hEq.trans hres
        · rw [if_neg hlt] at h
          obtain ⟨i, hlo, hhi, hdig, hres⟩ := lookupCandStep_sound candT len mask fuel (mid+1) hi h
          refine ⟨i, by omega, hhi, hdig, ?_⟩
          have hEq : lookupCandStep candT len mask (fuel+1) lo hi = lookupCandStep candT len mask fuel (mid+1) hi := by
            conv_lhs => rw [lookupCandStep]
            rw [if_neg hle, if_neg hd, if_neg hlt]
          exact hEq.trans hres

/-- Positive inversion for one packed-trie node lookup. -/
theorem childOf_sound (headers entries node d : ℕ)
    (h : childOf headers entries node d ≠ 65535) :
    ∃ i, i < (bits headers (node*24) 24 >>> 14) ∧
      digitE (bits entries (((bits headers (node*24) 24 &&& 16383)+i)*24) 24) = d ∧
      childOf headers entries node d =
        targetE (bits entries (((bits headers (node*24) 24 &&& 16383)+i)*24) 24) := by
  unfold childOf at h ⊢
  set hdr := bits headers (node*24) 24
  set base := hdr &&& 16383
  set len := hdr >>> 14
  obtain ⟨i, _hlo, hhi, hdig, hres⟩ := searchStep_sound entries base d 7 0 len h
  refine ⟨i, ?_, hdig, hres⟩
  simpa [len] using hhi

/-- Positive catalog soundness of depth-bounded packed-trie membership. -/
theorem memT_sound_lim (headers entries : ℕ) :
    ∀ (t : List ℕ) fuel node,
      memT headers entries t node = true → t.length ≤ fuel →
      t ∈ collectFrom headers entries fuel node
  | [], fuel, node, _, _ => by
    cases fuel <;> simp [collectFrom]
  | d :: ds, fuel, node, h, hlen => by
    cases fuel with
    | zero => simp at hlen
    | succ fuel =>
      simp only [List.length_cons] at hlen
      unfold memT at h
      simp only [Bool.and_eq_true, bne_iff_ne] at h
      obtain ⟨hpos, hrec⟩ := h
      obtain ⟨i, hi, hdig, htarget⟩ := childOf_sound headers entries node d hpos
      let hdr := bits headers (node*24) 24
      let base := hdr &&& 16383
      let e := bits entries ((base+i)*24) 24
      have hentry : e ∈ childEntries headers entries node := by
        unfold childEntries
        refine List.mem_map.mpr ⟨i, ?_, rfl⟩
        exact List.mem_range.mpr (by simpa [hdr] using hi)
      rw [htarget] at hrec
      have hdsrec : ds ∈ collectFrom headers entries fuel (targetE e) :=
        memT_sound_lim headers entries ds fuel (targetE e) hrec (by omega)
      have hinmap : d :: ds ∈ (collectFrom headers entries fuel (targetE e)).map (fun tail => digitE e :: tail) := by
        refine List.mem_map.mpr ⟨ds, hdsrec, ?_⟩
        rw [hdig]
      have hflat : d :: ds ∈ (childEntries headers entries node).flatMap (fun e0 =>
          (collectFrom headers entries fuel (targetE e0)).map (fun tail => digitE e0 :: tail)) :=
        List.mem_flatMap.mpr ⟨e, hentry, hinmap⟩
      rw [collectFrom]
      exact List.mem_cons.mpr (Or.inr hflat)

theorem memCat_sound (headers entries : ℕ) (t : List ℕ)
    (h : memCat headers entries t = true) : t ∈ collectCatalog headers entries := by
  simp only [memCat, Bool.and_eq_true, decide_eq_true_eq] at h
  exact memT_sound_lim headers entries t 5 0 h.2 h.1

theorem memCat_hmem {β : Type*} {headers entries : ℕ}
    {nodes : List (List ℕ × β)}
    (hcat : collectCatalog headers entries = nodes.map Prod.fst)
    (t : List ℕ) (h : memCat headers entries t = true) :
    ∃ ws, (t, ws) ∈ nodes := by
  have ht := memCat_sound headers entries t h
  rw [hcat, List.mem_map] at ht
  obtain ⟨⟨t0, ws⟩, hm, heq⟩ := ht
  cases heq
  exact ⟨ws, hm⟩


end E19PackedTrieSound

#print axioms E19PackedTrieSound.searchStep_sound
#print axioms E19PackedTrieSound.memT_sound_lim
#print axioms E19PackedTrieSound.memCat_hmem
