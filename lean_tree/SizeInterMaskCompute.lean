import E19m.Sat
import SizeInterMaskComputeCore
import SizeInterScanSemantics
import SizeInterListModel
import BitplaneLaneGeometry
import BitplaneMaskBridge
import BiglineFamilyBasic
import E19BiglineBridge

namespace SizeInterMaskCompute

open E19Sat E19Atomic E19AtomicMask
open SizeInterScanSemantics SizeInterMaximality SizeInterListModel BiglineFamilyBasic BitplaneLaneGeometry

theorem wfBlocks_bounds {bs : List Nat} (hw : wfBlocks bs = true) :
    ∀ m ∈ bs, m < 8192 := by
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  exact hw.1

theorem wfBlocks_nodup {bs : List Nat} (hw : wfBlocks bs = true) : bs.Nodup := by
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  exact hw.2

theorem mask_intersects_iff_decode_encode {m : Nat} (hm : m < 8192) (x : Finset (Fin 13)) :
    ((m &&& encode x) != 0) ↔ Intersects (decode 13 m) x := by
  rw [bne_iff_ne]
  have henc : encode (decode 13 m) = m := encode_decode hm
  conv_lhs => rw [← henc]
  rw [← encode_inter (decode 13 m) x]
  constructor
  · intro hne
    rw [Intersects, Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty] at hne
    exact hne rfl
  · intro hnon hzero
    have hc := count_encode ((decode 13 m) ∩ x)
    rw [hzero] at hc
    have hz0 : count 0 = 0 := by simp [count]
    rw [hz0] at hc
    have hcard0 : ((decode 13 m) ∩ x).card = 0 := hc.symm
    have hempty : (decode 13 m) ∩ x = ∅ := Finset.card_eq_zero.mp hcard0
    exact (Finset.nonempty_iff_ne_empty.mp hnon) hempty

theorem candInterCountMask_encode_eq_intersectsCountList
    (bs : List Nat) (hb : ∀ m ∈ bs, m < 8192) (x : Finset (Fin 13)) :
    candInterCountMask bs (encode x) =
      intersectsCountList (bs.map (decode 13)) x := by
  induction bs with
  | nil => rfl
  | cons m ms ih =>
    have hm : m < 8192 := hb m (by simp)
    have hms : ∀ n ∈ ms, n < 8192 := fun n hn => hb n (by simp [hn])
    change (if (m &&& encode x) != 0 then 1 else 0) + candInterCountMask ms (encode x) =
      (if Intersects (decode 13 m) x then 1 else 0) +
        intersectsCountList (ms.map (decode 13)) x
    rw [ih hms]
    by_cases hi : Intersects (decode 13 m) x
    · have hbv : (m &&& encode x) != 0 := (mask_intersects_iff_decode_encode hm x).mpr hi
      simp [hbv, hi]
    · have hbv : ¬ ((m &&& encode x) != 0) := by
        intro hh
        exact hi ((mask_intersects_iff_decode_encode hm x).mp hh)
      simp [hbv, hi]

theorem baseInterCountMask_encode_eq_interCountList
    {bs : List Nat} (hnd : bs.Nodup) (hb : ∀ m ∈ bs, m < 8192)
    {m : Nat} (hmem : m ∈ bs) (xcard : 0 < (decode 13 m).card) :
    baseInterCountMask bs m =
      interCountList (bs.map (decode 13)) (decode 13 m) := by
  have hdecodedNodup := BitplaneMaskBridge.nodup_decode13_map_of_nodup bs hnd hb
  have hmemdec : decode 13 m ∈ bs.map (decode 13) := List.mem_map.mpr ⟨m, hmem, rfl⟩
  have hincl := candInterCountMask_encode_eq_intersectsCountList bs hb (decode 13 m)
  have hmenc : encode (decode 13 m) = m := encode_decode (hb m hmem)
  rw [hmenc] at hincl
  have hself : Intersects (decode 13 m) (decode 13 m) := by
    unfold Intersects
    rw [Finset.inter_self]
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    rw [he, Finset.card_empty] at xcard
    exact Nat.lt_irrefl 0 xcard
  have hadd := BitplaneLaneGeometry.intersectsCountList_eq_interCountList_add_self
    (bs.map (decode 13)) (decode 13 m) hmemdec hdecodedNodup
  unfold baseInterCountMask
  rw [hincl, hadd]
  simp [hself]

theorem maxSizeMask_le_of_forall (bs : List Nat) (n : Nat)
    (h : ∀ m ∈ bs, popc m ≤ n) : maxSizeMask bs ≤ n := by
  induction bs with
  | nil => simp [maxSizeMask]
  | cons m ms ih =>
    have hm : popc m ≤ n := h m (by simp)
    have hms := ih (fun u hu => h u (by simp [hu]))
    change max (popc m) (maxSizeMask ms) ≤ n
    exact max_le hm hms

theorem popc_le_maxSizeMask {m : Nat} {bs : List Nat} (hmem : m ∈ bs) :
    popc m ≤ maxSizeMask bs := by
  induction bs with
  | nil => cases hmem
  | cons a ms ih =>
    rw [List.mem_cons] at hmem
    change popc m ≤ max (popc a) (maxSizeMask ms)
    rcases hmem with rfl | htail
    · exact le_max_left _ _
    · exact le_trans (ih htail) (le_max_right (popc a) (maxSizeMask ms))


/-- The mask arithmetic scan is complete for semantic tied-pass insertions.  This proof
uses validity only through the lower bound on existing line sizes, needed to identify
the self-hit in the inclusive mask count. -/
theorem passSizeInterMask_true_of_scanInsertionOK
    {bs : List Nat} (hw : wfBlocks bs = true)
    (hline3 : ∀ m ∈ bs, 3 ≤ popc m)
    {x : Finset (Fin 13)}
    (hscan : ScanInsertionOK (bs.toFinset.image (decode 13)) x) :
    passSizeInterMask bs (encode x) = true := by
  let F : Finset (Finset (Fin 13)) := bs.toFinset.image (decode 13)
  let lines : List (Finset (Fin 13)) := bs.map (decode 13)
  let sz : Nat := popc (encode x)
  have hb := wfBlocks_bounds hw
  have hndmask := wfBlocks_nodup hw
  have hnd : lines.Nodup := by
    exact BitplaneMaskBridge.nodup_decode13_map_of_nodup bs hndmask hb
  have hset : lines.toFinset = F := by
    exact BitplaneMaskBridge.toFinset_decode13_map bs
  have hpenc : sz = x.card := by
    dsimp [sz]
    rw [← card_decode, decode_encode]
  have hnotlines : x ∉ lines := by
    intro hx
    have hxF : x ∈ F := by
      rw [← hset]
      exact List.mem_toFinset.mpr hx
    exact hscan.notMem hxF
  have hcc_incl := candInterCountMask_encode_eq_intersectsCountList bs hb x
  have hcc_excl : intersectsCountList lines x = interCountList lines x := by
    exact intersectsCount_eq_interCountList_of_notMem lines x hnotlines
  have hcc_finsetlist : interCountList lines x = interCount F x := by
    exact interCountList_eq_interCount lines F x hnd hset
  have hcc : candInterCountMask bs (encode x) = interCount F x := by
    rw [hcc_incl, hcc_excl, hcc_finsetlist]
  have hpop_le : ∀ m ∈ bs, popc m ≤ x.card := by
    intro m hm
    have hmF : decode 13 m ∈ F := by
      apply Finset.mem_image.mpr
      exact ⟨m, List.mem_toFinset.mpr hm, rfl⟩
    have hz := hscan.sizeMax _ hmF
    rw [card_decode] at hz
    exact hz
  have hmxle : maxSizeMask bs ≤ sz := by
    rw [hpenc]
    exact maxSizeMask_le_of_forall bs x.card hpop_le
  unfold passSizeInterMask
  by_cases hlt : sz < maxSizeMask bs
  · omega
  · rw [if_neg hlt]
    by_cases hgt : maxSizeMask bs < sz
    · rw [if_pos hgt]
    · rw [if_neg hgt]
      apply List.all_eq_true.mpr
      intro m hm
      by_cases hsame : popc m = sz
      · rw [if_pos hsame]
        have hm3 := hline3 m hm
        have hmcardpos : 0 < (decode 13 m).card := by
          rw [card_decode]
          omega
        have hbase0 := baseInterCountMask_encode_eq_interCountList hndmask hb hm hmcardpos
        have hmemdec : decode 13 m ∈ lines := List.mem_map.mpr ⟨m, hm, rfl⟩
        have hbase1 : interCountList lines (decode 13 m) = interCount F (decode 13 m) := by
          exact interCountList_eq_interCount lines F (decode 13 m) hnd hset
        have hbase : baseInterCountMask bs m = interCount F (decode 13 m) := by
          rw [hbase0, hbase1]
        have hmF : decode 13 m ∈ F := by
          rw [← hset]
          exact List.mem_toFinset.mpr hmemdec
        have hcardtie : (decode 13 m).card = x.card := by
          rw [card_decode, hsame, hpenc]
        have htie := hscan.tiedPass _ hmF hcardtie
        apply of_decide_eq_true
        have hhit := mask_intersects_iff_decode_encode (hb m hm) x
        by_cases hi : Intersects (decode 13 m) x
        · have hbhit : (m &&& encode x) != 0 := hhit.mpr hi
          simp [hbhit]
          rw [hcc, hbase]
          simpa [hi] using htie
        · have hbhit : ¬ ((m &&& encode x) != 0) := by
            intro hh
            exact hi (hhit.mp hh)
          simp [hbhit]
          rw [hcc, hbase]
          simpa [hi] using htie
      · rw [if_neg hsame]

#print axioms passSizeInterMask_true_of_scanInsertionOK

/-- Full mask scan completeness.  This is the efficient executable replacement for the
kernel-infeasible direct `decide (ScanInsertionOK ...)`. -/
theorem quickScanMask_true_of_scanInsertionOK
    {bs : List Nat} (hw : wfBlocks bs = true)
    {x : Finset (Fin 13)}
    (hvalid : ValidBigline (bs.toFinset.image (decode 13)))
    (hscan : ScanInsertionOK (bs.toFinset.image (decode 13)) x) :
    quickScanMask bs (encode x, costof (popc (encode x))) = true := by
  let F : Finset (Finset (Fin 13)) := bs.toFinset.image (decode 13)
  have hfam : familyCost F = costF F :=
    E19BiglineBridge.familyCost_eq_costF F hvalid.1
  have hxline : lineCost x = costof x.card :=
    E19BiglineBridge.lineCost_eq_costof_of_size_range x hscan.sizeOk.1 hscan.sizeOk.2
  have hcostsem : costF F + costof x.card ≤ 23 := by
    have hc := hscan.costOk
    rw [hfam, hxline] at hc
    omega
  have hlegal : Legal F x :=
    ⟨hscan.sizeOk.1, hscan.sizeOk.2, hscan.pairLegal, hcostsem⟩
  have hlb : legalBits bs (encode x) = true := legalBits_of_legal hw hlegal
  simp only [legalBits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hlb
  rcases hlb with ⟨⟨⟨⟨hbndprop, h3prop⟩, h5prop⟩, hpairprop⟩, hcostprop⟩
  have hline3 : ∀ m ∈ bs, 3 ≤ popc m := by
    intro m hm
    have hmF : decode 13 m ∈ F := by
      apply Finset.mem_image.mpr
      exact ⟨m, List.mem_toFinset.mpr hm, rfl⟩
    have hz := (hvalid.1 _ hmF).1
    rw [card_decode] at hz
    exact hz
  have hpass := passSizeInterMask_true_of_scanInsertionOK hw hline3 hscan
  have hnotcontains : bs.contains (encode x) = false := by
    cases hc : bs.contains (encode x)
    · rfl
    · exfalso
      have hmem : encode x ∈ bs := List.contains_iff_mem.mp hc
      have hxF : x ∈ F := by
        apply Finset.mem_image.mpr
        exact ⟨encode x, List.mem_toFinset.mpr hmem, decode_encode x⟩
      exact hscan.notMem hxF
  unfold quickScanMask
  simp [hbndprop, h3prop, h5prop, hcostprop, hpass]
  constructor
  · intro hmem
    have hc : bs.contains (encode x) = true := List.contains_iff_mem.mpr hmem
    rw [hnotcontains] at hc
    contradiction
  · intro u hu
    exact beq_iff_eq.mp (hpairprop u hu)

#print axioms quickScanMask_true_of_scanInsertionOK

end SizeInterMaskCompute


