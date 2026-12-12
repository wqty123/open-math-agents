import BitplaneScanLogic
import BitplaneFixedColoringCompute
import E19m.SplitUnionBridge
import E19m.FixedSlotColoringBridge
import Mathlib.Tactic

namespace BitplaneFixedColoringReflection

open BitplaneCount4 BitplaneCompare4 BitplaneScanLogic E19AtomicMask E19Split

def laneColorCB (cb : List Nat) (lane : Nat) : Nat :=
  bval (laneBit (getN cb 0) lane) + 2 * bval (laneBit (getN cb 1) lane) +
    4 * bval (laneBit (getN cb 2) lane) + 8 * bval (laneBit (getN cb 3) lane)

theorem laneBit_foldOrB (xs : List Nat) (lane : Nat) :
    laneBit (foldOrB xs) lane = xs.any (fun x => laneBit x lane) := by
  induction xs with
  | nil => simp [foldOrB, laneBit ]
  | cons x xs ih => simp [foldOrB, laneBit_lor, ih]

theorem laneBit_interObject (a b : List Nat) (lane : Nat) :
    laneBit (interObject a b) lane =
      (List.range 13).any fun v => laneBit (getN a v) lane && laneBit (getN b v) lane := by
  simp [interObject, laneBit_foldOrB]
  exact List.any_congr rfl fun v => laneBit_land (getN a v) (getN b v) lane

theorem laneBit_colorEqPlane {width lane : Nat} (hl : lane < width) (a b : List Nat) :
    laneBit (colorEqPlane (fullMask width) a b) lane =
      decide (laneColorCB a lane = laneColorCB b lane) := by
  have hf : laneBit (fullMask width) lane = true := laneBit_fullMask hl
  simp [colorEqPlane, bvNot, laneColorCB, laneBit_land, laneBit_xor, hf, bval]
  cases a0 : laneBit (getN a 0) lane <;>
  cases a1 : laneBit (getN a 1) lane <;>
  cases a2 : laneBit (getN a 2) lane <;>
  cases a3 : laneBit (getN a 3) lane <;>
  cases b0 : laneBit (getN b 0) lane <;>
  cases b1 : laneBit (getN b 1) lane <;>
  cases b2 : laneBit (getN b 2) lane <;>
  cases b3 : laneBit (getN b 3) lane <;> simp [a0,a1,a2,a3,b0,b1,b2,b3]

theorem laneBit_invalidColorPlane {width lane : Nat} (hl : lane < width) (cb : List Nat) :
    laneBit (invalidColorPlane (fullMask width) cb) lane = decide (13 ≤ laneColorCB cb lane) := by
  simp [invalidColorPlane, laneColorCB, laneBit_land, laneBit_lor, bval]
  cases c0 : laneBit (getN cb 0) lane <;>
  cases c1 : laneBit (getN cb 1) lane <;>
  cases c2 : laneBit (getN cb 2) lane <;>
  cases c3 : laneBit (getN cb 3) lane <;> simp [c0,c1,c2,c3]

theorem mem_rowIndexPairsB {n i j : Nat} :
    (i, j) ∈ rowIndexPairsB n ↔ i < n ∧ i < j ∧ j < n := by
  unfold rowIndexPairsB
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, ha, hb⟩
    rw [List.mem_range] at ha
    rw [List.mem_map] at hb
    rcases hb with ⟨b, hb, hab⟩
    rw [List.mem_range'] at hb
    rcases hb with ⟨t, ht, rfl⟩
    have hi : a = i := congrArg Prod.fst hab
    have hj : a + 1 + 1 * t = j := congrArg Prod.snd hab
    omega
  · rintro ⟨hin, hij, hjn⟩
    refine ⟨i, ?_, ?_⟩
    · rw [List.mem_range]; exact hin
    · rw [List.mem_map]
      refine ⟨j, ?_, rfl⟩
      rw [List.mem_range']
      refine ⟨j-i-1, ?_, ?_⟩
      · omega
      · omega

theorem laneBit_pairCollision {width lane : Nat} (hl : lane < width)
    (obja cbA objb cbB : List Nat) :
    laneBit (pairCollision (fullMask width) obja cbA objb cbB) lane =
      (decide (laneColorCB cbA lane = laneColorCB cbB lane) &&
        (List.range 13).any fun v => laneBit (getN obja v) lane && laneBit (getN objb v) lane) := by
  simp [pairCollision, laneBit_land, laneBit_colorEqPlane hl, laneBit_interObject]


theorem pairCollision_false_of_zero {width lane : Nat} (hl : lane < width)
    (objs colors : List (List Nat))
    (hzero : pairwiseCollisionPlane (fullMask width) objs colors = 0)
    {i j : Nat} (hij : i < j) (hj : j < objs.length) :
    laneBit (pairCollision (fullMask width)
      (objs.getD i []) (colors.getD i []) (objs.getD j []) (colors.getD j [])) lane = false := by
  have hp : (i,j) ∈ rowIndexPairsB objs.length := mem_rowIndexPairsB.mpr ⟨by omega, hij, hj⟩
  have hz := laneBit_false_of_eq_zero _ lane hzero
  unfold pairwiseCollisionPlane at hz
  rw [laneBit_foldOrB] at hz
  by_contra hn
  cases hb : laneBit (pairCollision (fullMask width)
      (objs.getD i []) (colors.getD i []) (objs.getD j []) (colors.getD j [])) lane
  · exact hn hb
  · have hany : (((rowIndexPairsB objs.length).map fun ij =>
        pairCollision (fullMask width) (objs.getD ij.1 []) (colors.getD ij.1 [])
          (objs.getD ij.2 []) (colors.getD ij.2 [])).any fun x => laneBit x lane) = true := by
      apply List.any_eq_true.mpr
      exact ⟨_, List.mem_map.mpr ⟨(i,j), hp, rfl⟩, hb⟩
    rw [hany] at hz
    cases hz

theorem invalidColor_lt13_of_zero {width lane : Nat} (hl : lane < width)
    (colors : List (List Nat))
    (hzero : invalidColorsPlane (fullMask width) colors = 0)
    {i : Nat} (hi : i < colors.length) :
    laneColorCB (colors.getD i []) lane < 13 := by
  have hz := laneBit_false_of_eq_zero _ lane hzero
  unfold invalidColorsPlane at hz
  rw [laneBit_foldOrB] at hz
  have hb : laneBit (invalidColorPlane (fullMask width) (colors.getD i [])) lane = false := by
    by_contra hn
    cases hb : laneBit (invalidColorPlane (fullMask width) (colors.getD i [])) lane
    · exact hn hb
    · have hmem : invalidColorPlane (fullMask width) (colors.getD i []) ∈
          colors.map fun cb => invalidColorPlane (fullMask width) cb := by
        apply List.mem_map.mpr
        refine ⟨colors.getD i [], ?_, rfl⟩
        rw [List.getD_eq_getElem colors [] hi]
        exact List.getElem_mem hi
      have hany : ((colors.map fun cb => invalidColorPlane (fullMask width) cb).any
          fun x => laneBit x lane) = true :=
        List.any_eq_true.mpr ⟨_, hmem, hb⟩
      rw [hany] at hz
      cases hz
  rw [laneBit_invalidColorPlane hl] at hb
  have hnle : ¬ 13 ≤ laneColorCB (colors.getD i []) lane := of_decide_eq_false hb
  omega


def laneLineC (lv : List Nat) (lane : Nat) : Finset (Fin 13) :=
  Finset.univ.filter (fun v => laneBit (getN lv v.val) lane = true)

theorem mem_laneLineC (lv : List Nat) (lane : Nat) (v : Fin 13) :
    v ∈ laneLineC lv lane ↔ laneBit (getN lv v.val) lane = true := by
  simp [laneLineC]

theorem inter_empty_of_pairCollision_false {width lane : Nat} (hl : lane < width)
    (obja cbA objb cbB : List Nat)
    (hfalse : laneBit (pairCollision (fullMask width) obja cbA objb cbB) lane = false)
    (hcolor : laneColorCB cbA lane = laneColorCB cbB lane) :
    (laneLineC obja lane ∩ laneLineC objb lane) = ∅ := by
  have hpc := laneBit_pairCollision hl obja cbA objb cbB
  rw [hpc] at hfalse
  have hd : decide (laneColorCB cbA lane = laneColorCB cbB lane) = true := by simp [hcolor]
  have hanyfalse : ((List.range 13).any fun v =>
      laneBit (getN obja v) lane && laneBit (getN objb v) lane) = false := by
    cases hany : ((List.range 13).any fun v =>
      laneBit (getN obja v) lane && laneBit (getN objb v) lane)
    · rfl
    · simp [hd, hany] at hfalse
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxmem := Finset.mem_inter.mp hx
  have ha := (mem_laneLineC obja lane x).mp hxmem.1
  have hb := (mem_laneLineC objb lane x).mp hxmem.2
  have hrange : x.val ∈ List.range 13 := List.mem_range.mpr x.isLt
  have htrue : ((List.range 13).any fun v =>
      laneBit (getN obja v) lane && laneBit (getN objb v) lane) = true := by
    apply List.any_eq_true.mpr
    refine ⟨x.val, hrange, ?_⟩
    rw [Bool.and_eq_true]
    -- object planes are indexed by vertex value
    simpa using And.intro ha hb
  rw [htrue] at hanyfalse
  cases hanyfalse


theorem indexedDisjoint_of_bitplane_fixed_zero
    {width lane : Nat} (hl : lane < width)
    (objs colors : List (List Nat)) (fixedBlocks : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width) objs colors = 0)
    (hbad : invalidColorsPlane (fullMask width) colors = 0)
    (hobjlen : objs.length = fixedBlocks.length)
    (hclen : colors.length = fixedBlocks.length)
    (hmask : ∀ i, i < fixedBlocks.length →
      encode (laneLineC (objs.getD i []) lane) = fixedBlocks.getD i 0)
    (hcolor : ∀ i, i < fixedBlocks.length →
      laneColorCB (colors.getD i []) lane = colorAt packed i) :
    indexedDisjoint fixedBlocks.zipIdx packed := by
  intro bp hbp bq hbq hne hceq
  rcases bp with ⟨bm, bi⟩
  rcases bq with ⟨bn, bj⟩
  obtain ⟨_, hi, hbpi⟩ := List.mem_zipIdx hbp
  obtain ⟨_, hj, hbqj⟩ := List.mem_zipIdx hbq
  simp at hbpi hbqj hi hj
  simp only at hne hceq
  have ordered_disjoint : ∀ {a b : Nat}, a < b → b < fixedBlocks.length →
      colorAt packed a = colorAt packed b →
      (fixedBlocks.getD a 0 &&& fixedBlocks.getD b 0) = 0 := by
    intro a b hab hbL hceqab
    have haO : a < objs.length := by omega
    have hbO : b < objs.length := by omega
    have hfalse := pairCollision_false_of_zero hl objs colors hcoll hab hbO
    have hca : laneColorCB (colors.getD a []) lane = colorAt packed a := hcolor a (by omega)
    have hcb : laneColorCB (colors.getD b []) lane = colorAt packed b := hcolor b hbL
    have hclane : laneColorCB (colors.getD a []) lane = laneColorCB (colors.getD b []) lane := by
      rw [hca, hcb, hceqab]
    have hempty := inter_empty_of_pairCollision_false hl
      (objs.getD a []) (colors.getD a []) (objs.getD b []) (colors.getD b []) hfalse hclane
    have hma : encode (laneLineC (objs.getD a []) lane) = fixedBlocks.getD a 0 := hmask a (by omega)
    have hmb : encode (laneLineC (objs.getD b []) lane) = fixedBlocks.getD b 0 := hmask b hbL
    calc
      fixedBlocks.getD a 0 &&& fixedBlocks.getD b 0
          = encode (laneLineC (objs.getD a []) lane) &&& encode (laneLineC (objs.getD b []) lane) := by
            rw [hma, hmb]
      _ = encode ((laneLineC (objs.getD a []) lane) ∩ (laneLineC (objs.getD b []) lane)) := by
            rw [encode_inter]
      _ = encode (∅ : Finset (Fin 13)) := by rw [hempty]
      _ = 0 := rfl
  have hdai : fixedBlocks.getD bi 0 = fixedBlocks[bi] := List.getD_eq_getElem fixedBlocks 0 hi
  have hdbj : fixedBlocks.getD bj 0 = fixedBlocks[bj] := List.getD_eq_getElem fixedBlocks 0 hj
  rw [hbpi, hbqj, ← hdai, ← hdbj]
  by_cases hij : bi < bj
  · exact ordered_disjoint hij hj hceq
  · have hji : bj < bi := by omega
    have hz := ordered_disjoint hji hi hceq.symm
    rw [Nat.land_comm] at hz
    exact hz


theorem colorCertificateOK_of_bitplane_fixed_zero
    {width lane : Nat} (hl : lane < width)
    (objs colors : List (List Nat)) (fixedBlocks : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width) objs colors = 0)
    (hbad : invalidColorsPlane (fullMask width) colors = 0)
    (hobjlen : objs.length = fixedBlocks.length)
    (hclen : colors.length = fixedBlocks.length)
    (hmask : ∀ i, i < fixedBlocks.length →
      encode (laneLineC (objs.getD i []) lane) = fixedBlocks.getD i 0)
    (hcolor : ∀ i, i < fixedBlocks.length →
      laneColorCB (colors.getD i []) lane = colorAt packed i) :
    colorCertificateOK 13 fixedBlocks packed = true := by
  have hd : indexedDisjoint fixedBlocks.zipIdx packed :=
    indexedDisjoint_of_bitplane_fixed_zero hl objs colors fixedBlocks packed
      hcoll hbad hobjlen hclen hmask hcolor
  rw [colorCertificateOK]
  simp only [Bool.and_eq_true]
  constructor
  · constructor
    · rw [blocksBoundOK]
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro b hb
      rw [List.mem_iff_getElem] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      have hm := hmask i hi
      have hdget : fixedBlocks.getD i 0 = fixedBlocks[i] := List.getD_eq_getElem fixedBlocks 0 hi
      rw [← hdget, ← hm]
      exact encode_lt _
    · exact disjointGroupsOK_of_indexedDisjoint hd
  · rw [colorBoundOK]
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro bp hbp
    rcases bp with ⟨bm, bi⟩
    obtain ⟨_, hi, _⟩ := List.mem_zipIdx hbp
    simp at hi
    have hiC : bi < colors.length := by omega
    have hlt := invalidColor_lt13_of_zero hl colors hbad hiC
    have hc := hcolor bi hi
    rw [hc] at hlt
    exact hlt


theorem proper_coloring_of_bitplane_fixed_zero
    {width lane : Nat} (hl : lane < width)
    (objs colors : List (List Nat)) (fixedBlocks : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width) objs colors = 0)
    (hbad : invalidColorsPlane (fullMask width) colors = 0)
    (hobjlen : objs.length = fixedBlocks.length)
    (hclen : colors.length = fixedBlocks.length)
    (hmask : ∀ i, i < fixedBlocks.length →
      encode (laneLineC (objs.getD i []) lane) = fixedBlocks.getD i 0)
    (hcolor : ∀ i, i < fixedBlocks.length →
      laneColorCB (colors.getD i []) lane = colorAt packed i) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ fixedBlocks.toFinset.image (decode 13) →
      B ∈ fixedBlocks.toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  colorCertificate_sound (colorCertificateOK_of_bitplane_fixed_zero
    hl objs colors fixedBlocks packed hcoll hbad hobjlen hclen hmask hcolor)






theorem covers_encode_pairMask_fin (A : Finset (Fin 13)) (u v : Fin 13) :
    covers (encode A) (pairMask (u.val, v.val)) = true ↔ u ∈ A ∧ v ∈ A := by
  let p := pairMask (u.val, v.val)
  rw [covers]
  simp only [decide_eq_true_eq]
  constructor
  · intro heq
    constructor
    · have hp : (pairMask (u.val, v.val)).testBit u.val = true := by
        simp [pairMask, bit, Nat.testBit_or, Nat.testBit_two_pow]
      have ht := congrArg (fun x => x.testBit u.val) heq
      rw [Nat.testBit_and, hp] at ht
      simp at ht
      exact (testBit_encode A u).mp ht
    · have hp : (pairMask (u.val, v.val)).testBit v.val = true := by
        simp [pairMask, bit, Nat.testBit_or, Nat.testBit_two_pow]
      have ht := congrArg (fun x => x.testBit v.val) heq
      rw [Nat.testBit_and, hp] at ht
      simp at ht
      exact (testBit_encode A v).mp ht
  · intro hmem
    apply Nat.eq_of_testBit_eq
    intro t
    cases hp : (pairMask (u.val, v.val)).testBit t
    · simp [Nat.testBit_and, hp]
    · simp [Nat.testBit_and, hp]
      have hp' : (((1 <<< u.val) ||| (1 <<< v.val)).testBit t = true) := by
        simpa [pairMask, bit] using hp
      rw [pairMask_bit] at hp'
      rcases hp' with rfl | rfl
      · exact (testBit_encode A u).mpr hmem.1
      · exact (testBit_encode A v).mpr hmem.2



theorem getN_eq_listGetD (lv : List Nat) (n : Nat) : getN lv n = lv.getD n 0 := by
  induction lv generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih => cases n <;> simp [getN, List.getD, ih]

def laneMasksOfPlanes (rows : List (List Nat)) (lane : Nat) : List Nat :=
  rows.map fun lv => encode (laneLineC lv lane)

/-- Pure Nat/Bool extraction of one vertex contribution to a 13-bit row mask. -/
def extractBit13 (lv : List Nat) (lane v : Nat) : Nat :=
  if laneBit (getN lv v) lane then 1 <<< v else 0

/-- Pure Nat/Bool extraction of the 13-bit row mask at one lane. -/
def extractMask13 (lv : List Nat) (lane : Nat) : Nat :=
  extractBit13 lv lane 0 |||
    (extractBit13 lv lane 1 |||
      (extractBit13 lv lane 2 |||
        (extractBit13 lv lane 3 |||
          (extractBit13 lv lane 4 |||
            (extractBit13 lv lane 5 |||
              (extractBit13 lv lane 6 |||
                (extractBit13 lv lane 7 |||
                  (extractBit13 lv lane 8 |||
                    (extractBit13 lv lane 9 |||
                      (extractBit13 lv lane 10 |||
                        (extractBit13 lv lane 11 |||
                          extractBit13 lv lane 12)))))))))))

theorem laneBit_extractBit13 (lv : List Nat) (lane v j : Nat) :
    laneBit (extractBit13 lv lane v) j =
      (laneBit (getN lv v) lane && decide (v = j)) := by
  unfold extractBit13
  cases h : laneBit (getN lv v) lane
  · simp [laneBit]
  · simp [laneBit, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem laneBit_extractMask13 (lv : List Nat) (lane v : Nat) (hv : v < 13) :
    laneBit (extractMask13 lv lane) v = laneBit (getN lv v) lane := by
  unfold extractMask13
  interval_cases v <;> simp [laneBit_lor, laneBit_extractBit13]

theorem extractBit13_lt_8192 (lv : List Nat) (lane v : Nat) (hv : v < 13) :
    extractBit13 lv lane v < 2 ^ 13 := by
  unfold extractBit13
  cases h : laneBit (getN lv v) lane
  · simp
  · simp [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hv

theorem extractMask13_lt_8192 (lv : List Nat) (lane : Nat) :
    extractMask13 lv lane < 2 ^ 13 := by
  unfold extractMask13
  exact Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 0 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 1 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 2 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 3 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 4 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 5 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 6 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 7 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 8 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 9 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 10 (by decide))
    (Nat.or_lt_two_pow (extractBit13_lt_8192 lv lane 11 (by decide))
      (extractBit13_lt_8192 lv lane 12 (by decide)))))))))))))

theorem extractMask13_high_testBit_false (lv : List Nat) (lane j : Nat) (hj : 13 ≤ j) :
    (extractMask13 lv lane).testBit j = false := by
  have hsmall : extractMask13 lv lane < 2 ^ j :=
    (extractMask13_lt_8192 lv lane).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  exact Nat.testBit_lt_two_pow hsmall

theorem encode_laneLineC_eq_extractMask13 (lv : List Nat) (lane : Nat) :
    encode (laneLineC lv lane) = extractMask13 lv lane := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 13
  · rw [Bool.eq_iff_iff]
    rw [testBit_encode (laneLineC lv lane) ⟨j, hj⟩]
    have hx := laneBit_extractMask13 lv lane j hj
    rw [laneBit] at hx
    rw [hx]
    exact mem_laneLineC lv lane ⟨j, hj⟩
  · have hjge : 13 ≤ j := Nat.le_of_not_lt hj
    have hsmall : encode (laneLineC lv lane) < 2 ^ j :=
      (encode_lt _).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) hjge)
    rw [Nat.testBit_lt_two_pow hsmall, extractMask13_high_testBit_false lv lane j hjge]

theorem laneMasksOfPlanes_eq_extract (rows : List (List Nat)) (lane : Nat) :
    laneMasksOfPlanes rows lane =
      rows.map fun lv => extractMask13 lv lane := by
  rw [laneMasksOfPlanes]
  apply List.map_congr_left
  intro lv hlv
  exact encode_laneLineC_eq_extractMask13 lv lane

#print axioms laneMasksOfPlanes_eq_extract

theorem covers_encode_laneLineC_pair_iff
    (lv : List Nat) (lane : Nat) (u v : Fin 13) :
    covers (encode (laneLineC lv lane)) (pairMask (u.val, v.val)) = true ↔
      (laneBit (lv.getD u.val 0) lane && laneBit (lv.getD v.val 0) lane) = true := by
  rw [covers_encode_pairMask_fin]
  simp [mem_laneLineC, Bool.and_eq_true, getN_eq_listGetD]

theorem conflictVal_true_iff_exists_cover
    (rows : List (List Nat)) (lane : Nat) (u v : Fin 13) :
    BitplaneScanLogic.conflictVal rows u.val v.val lane = true ↔
      ∃ lv ∈ rows, covers (encode (laneLineC lv lane)) (pairMask (u.val, v.val)) = true := by
  unfold BitplaneScanLogic.conflictVal
  rw [List.any_eq_true]
  constructor
  · rintro ⟨lv, hlv, hb⟩
    exact ⟨lv, hlv, (covers_encode_laneLineC_pair_iff lv lane u v).mpr hb⟩
  · rintro ⟨lv, hlv, hb⟩
    exact ⟨lv, hlv, (covers_encode_laneLineC_pair_iff lv lane u v).mp hb⟩

theorem coverCount_laneMasks_eq_zero_iff_not_conflict
    (rows : List (List Nat)) (lane : Nat) (u v : Fin 13) :
    coverCount (laneMasksOfPlanes rows lane) (pairMask (u.val, v.val)) = 0 ↔
      BitplaneScanLogic.conflictVal rows u.val v.val lane = false := by
  constructor
  · intro hcov
    cases hcv : BitplaneScanLogic.conflictVal rows u.val v.val lane
    · rfl
    · rw [conflictVal_true_iff_exists_cover] at hcv
      obtain ⟨lv, hlv, hb⟩ := hcv
      have hm : encode (laneLineC lv lane) ∈ laneMasksOfPlanes rows lane :=
        List.mem_map.mpr ⟨lv, hlv, rfl⟩
      have hf : encode (laneLineC lv lane) ∈
          (laneMasksOfPlanes rows lane).filter fun b => covers b (pairMask (u.val, v.val)) := by
        exact List.mem_filter.mpr ⟨hm, hb⟩
      have hpos : 0 < ((laneMasksOfPlanes rows lane).filter fun b =>
          covers b (pairMask (u.val, v.val))).length :=
        List.length_pos_iff_exists_mem.mpr ⟨_, hf⟩
      have hne : coverCount (laneMasksOfPlanes rows lane) (pairMask (u.val, v.val)) ≠ 0 := by
        rw [coverCount]
        exact Nat.ne_of_gt hpos
      cases hne hcov
  · intro hcv
    rw [coverCount]
    by_contra hlen
    have hmem := List.length_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hlen)
    obtain ⟨m, hm⟩ := hmem
    rw [List.mem_filter] at hm
    rw [laneMasksOfPlanes, List.mem_map] at hm
    obtain ⟨lv, hlv, hmenc⟩ := hm.1
    subst m
    have hcov := hm.2
    have htrue : BitplaneScanLogic.conflictVal rows u.val v.val lane = true := by
      rw [conflictVal_true_iff_exists_cover]
      exact ⟨lv, hlv, hcov⟩
    rw [htrue] at hcv
    cases hcv

#print axioms coverCount_laneMasks_eq_zero_iff_not_conflict

#print axioms covers_encode_pairMask_fin


theorem getN_map_range (f : Nat → Nat) {n v : Nat} (hv : v < n) :
    getN ((List.range n).map f) v = f v := by
  rw [getN_eq_listGetD]
  have hlen : v < ((List.range n).map f).length := by simp [hv]
  rw [List.getD_eq_getElem _ 0 hlen]
  rw [List.getElem_map]
  have hlr : v < (List.range n).length := by simpa using hv
  rw [List.getElem_range hlr]

theorem mem_decode_pairMask_fin (u v x : Fin 13) :
    x ∈ decode 13 (pairMask (u.val, v.val)) ↔ x = u ∨ x = v := by
  rw [decode]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ht
    have hp : (((1 <<< u.val) ||| (1 <<< v.val)).testBit x.val = true) := by
      simpa [pairMask, bit] using ht
    rw [pairMask_bit] at hp
    rcases hp with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  · intro h
    rcases h with h | h
    · rw [h]
      have hp : (((1 <<< u.val) ||| (1 <<< v.val)).testBit u.val = true) := by
        rw [pairMask_bit]; exact Or.inl rfl
      simpa [pairMask, bit] using hp
    · rw [h]
      have hp : (((1 <<< u.val) ||| (1 <<< v.val)).testBit v.val = true) := by
        rw [pairMask_bit]; exact Or.inr rfl
      simpa [pairMask, bit] using hp


theorem laneBit_zero (lane : Nat) : laneBit 0 lane = false := by
  simp [laneBit]

theorem laneLineC_pairSlotPlanes {lane ones active : Nat} {i j : Nat}
    (hi : i < 13) (hj : j < 13) :
    laneLineC (pairSlotPlanes ones active i j) lane =
      if laneBit active lane = true then
        decode 13 (pairMask (i, j))
      else (∅ : Finset (Fin 13)) := by
  ext x
  rw [mem_laneLineC]
  have hg : getN (pairSlotPlanes ones active i j) x.val =
      (if x.val = i || x.val = j then active else 0) := by
    rw [pairSlotPlanes, getN_map_range _ x.isLt]
  rw [hg]
  have hd : x ∈ decode 13 (pairMask (i, j)) ↔ x.val = i ∨ x.val = j := by
    constructor
    · intro hm
      rcases (mem_decode_pairMask_fin ⟨i, hi⟩ ⟨j, hj⟩ x).mp hm with hx | hx
      · exact Or.inl (congrArg Fin.val hx)
      · exact Or.inr (congrArg Fin.val hx)
    · intro hp
      apply (mem_decode_pairMask_fin ⟨i, hi⟩ ⟨j, hj⟩ x).mpr
      rcases hp with hxi | hxj
      · exact Or.inl (Fin.ext hxi)
      · exact Or.inr (Fin.ext hxj)
  cases ha : laneBit active lane
  · by_cases hp : x.val = i ∨ x.val = j <;> simp [hp, ha, laneBit_zero]
  · by_cases hp : x.val = i ∨ x.val = j <;> simp [hp, ha, hd, laneBit_zero]

theorem pairMask_lt_8192 {i j : Nat} (hi : i < 13) (hj : j < 13) :
    pairMask (i, j) < 8192 := by
  rw [pairMask, bit, bit, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
  exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) hi)
    (Nat.pow_lt_pow_right (by decide) hj)

theorem encode_laneLineC_pairSlotPlanes {lane ones active : Nat} {i j : Nat}
    (hi : i < 13) (hj : j < 13) :
    encode (laneLineC (pairSlotPlanes ones active i j) lane) =
      if laneBit active lane = true then pairMask (i, j) else 0 := by
  rw [laneLineC_pairSlotPlanes hi hj]
  cases ha : laneBit active lane
  · simp
    exact (encode_eq_zero (∅ : Finset (Fin 13))).mpr rfl
  · simp [ha]
    exact encode_decode (pairMask_lt_8192 hi hj)


theorem laneBit_coverPairGo (slots : List (List Nat)) (i j lane : Nat) :
    laneBit (coverPairGo i j slots) lane =
      slots.any fun slot =>
        laneBit (getN slot i) lane && laneBit (getN slot j) lane := by
  induction slots with
  | nil => simp [coverPairGo, laneBit_zero]
  | cons slot rest ih =>
      simp [coverPairGo, laneBit_lor, laneBit_land, ih]

theorem coverPairVal_eq_conflictVal (slots : List (List Nat)) (i j lane : Nat) :
    (slots.any fun slot =>
        laneBit (getN slot i) lane && laneBit (getN slot j) lane) =
      BitplaneScanLogic.conflictVal slots i j lane := by
  simp [BitplaneScanLogic.conflictVal, getN_eq_listGetD]


theorem pairSlot_active_iff_coverCount_zero
    {width lane i j : Nat} {bigSlots : List (List Nat)}
    (hlane : lane < width) (hi : i < 13) (hj : j < 13) :
    laneBit (bvNot (fullMask width) (coverPairGo i j bigSlots)) lane = true ↔
      coverCount (laneMasksOfPlanes bigSlots lane) (pairMask (i, j)) = 0 := by
  have hp : laneBit (coverPairGo i j bigSlots) lane =
      BitplaneScanLogic.conflictVal bigSlots i j lane := by
    rw [laneBit_coverPairGo, coverPairVal_eq_conflictVal]
  have hc := coverCount_laneMasks_eq_zero_iff_not_conflict bigSlots lane ⟨i, hi⟩ ⟨j, hj⟩
  cases hcv : BitplaneScanLogic.conflictVal bigSlots i j lane
  · have hz := hc.mpr hcv
    have hcovlane : laneBit (coverPairGo i j bigSlots) lane = false := by
      rw [hp]
      exact hcv
    simp [bvNot, laneBit_xor, laneBit_fullMask hlane, hcovlane, hz]
  · have hnz : coverCount (laneMasksOfPlanes bigSlots lane) (pairMask (i, j)) ≠ 0 := by
      intro hz
      have hf := hc.mp hz
      rw [hf] at hcv
      cases hcv
    have hcovlane : laneBit (coverPairGo i j bigSlots) lane = true := by
      rw [hp]
      exact hcv
    simp [bvNot, laneBit_xor, laneBit_fullMask hlane, hcovlane, hnz]

theorem fixedPairPlanes_laneMasks
    {width lane : Nat} {bigSlots : List (List Nat)} {pairs : List (Nat × Nat)}
    (hlane : lane < width)
    (hpairs : ∀ ij ∈ pairs, ij.1 < 13 ∧ ij.2 < 13) :
    (fixedPairPlanesGo (fullMask width) bigSlots pairs).map
        (fun pl => encode (laneLineC pl lane)) =
      pairs.map fun ij =>
        if coverCount (laneMasksOfPlanes bigSlots lane) (pairMask ij) = 0 then
          pairMask ij
        else 0 := by
  induction pairs with
  | nil => simp [fixedPairPlanesGo]
  | cons ij rest ih =>
      simp [fixedPairPlanesGo]
      constructor
      · have hb := hpairs ij (by simp)
        rw [encode_laneLineC_pairSlotPlanes hb.1 hb.2]
        have hcond := pairSlot_active_iff_coverCount_zero (bigSlots := bigSlots) hlane hb.1 hb.2
        by_cases hz : coverCount (laneMasksOfPlanes bigSlots lane) (pairMask ij) = 0
        · have ht := hcond.mpr hz
          simp [hz, ht]
        · have hf : laneBit (bvNot (fullMask width) (coverPairGo ij.1 ij.2 bigSlots)) lane = false := by
            cases hbv : laneBit (bvNot (fullMask width) (coverPairGo ij.1 ij.2 bigSlots)) lane
            · rfl
            · have hz' := hcond.mp hbv
              exact False.elim (hz hz')
          simp [hz, hf]
      · exact ih (fun x hx => hpairs x (by simp [hx]))


@[simp]
theorem covers_zero_pairMask (i j : Nat) :
    covers 0 (pairMask (i, j)) = false := by
  have hpne : pairMask (i, j) ≠ 0 := by
    intro hz
    have hp : (((1 <<< i) ||| (1 <<< j)).testBit i = true) := by
      rw [pairMask_bit]
      exact Or.inl rfl
    have hb : (pairMask (i, j)).testBit i = true := by
      simpa [pairMask, bit] using hp
    rw [hz] at hb
    simp at hb
  rw [covers]
  simp only [decide_eq_false_iff_not]
  intro h
  rw [Nat.and_zero] at h
  exact hpne h.symm

theorem coverCount_padLargeSlots_eq (large : List Nat) (ij : Nat × Nat) :
    coverCount (padLargeSlots large) (pairMask ij) =
      coverCount large (pairMask ij) := by
  rw [padLargeSlots, coverCount, coverCount, List.filter_append]
  have hz : (List.replicate (11 - large.length) 0).filter
      (fun b => covers b (pairMask ij)) = [] := by
    rw [List.filter_replicate]
    rw [covers_zero_pairMask ij.1 ij.2]
    simp
  rw [hz]
  simp

theorem fixedPairSlots_padLargeSlots_eq (large : List Nat) :
    fixedPairSlots (padLargeSlots large) = fixedPairSlots large := by
  simp [fixedPairSlots, coverCount_padLargeSlots_eq]

theorem pairIndicesB13_bounds :
    ∀ ij ∈ pairIndicesB 13, ij.1 < 13 ∧ ij.2 < 13 := by
  decide


theorem fixedPairSlots_eq_pairIndicesB_map (large : List Nat) :
    fixedPairSlots large =
      (pairIndicesB 13).map fun ij =>
        if coverCount large (pairMask ij) = 0 then pairMask ij else 0 := rfl

theorem laneMasks_fixedObjectPlanes_eq_fixedCompletionSlots
    {width lane : Nat} {bigSlots : List (List Nat)} {large : List Nat}
    (hlane : lane < width)
    (hbig : laneMasksOfPlanes bigSlots lane = padLargeSlots large) :
    (fixedObjectPlanes (fullMask width) bigSlots).map
        (fun pl => encode (laneLineC pl lane)) =
      fixedCompletionSlots large := by
  have htail := fixedPairPlanes_laneMasks
    (width := width) (lane := lane) (bigSlots := bigSlots)
    (pairs := pairIndicesB 13) hlane pairIndicesB13_bounds
  rw [hbig] at htail
  calc
    (fixedObjectPlanes (fullMask width) bigSlots).map
        (fun pl => encode (laneLineC pl lane))
        = laneMasksOfPlanes bigSlots lane ++
          ((fixedPairPlanesGo (fullMask width) bigSlots (pairIndicesB 13)).map
            (fun pl => encode (laneLineC pl lane))) := by
          simp [fixedObjectPlanes, laneMasksOfPlanes, List.map_append]
    _ = padLargeSlots large ++ fixedPairSlots large := by
          rw [hbig, htail, fixedPairSlots_eq_pairIndicesB_map]
          simp [coverCount_padLargeSlots_eq]
    _ = fixedCompletionSlots large := rfl

#print axioms laneMasks_fixedObjectPlanes_eq_fixedCompletionSlots

#print axioms fixedPairPlanes_laneMasks

#print axioms laneBit_coverPairGo
#print axioms coverPairVal_eq_conflictVal

#print axioms encode_laneLineC_pairSlotPlanes

def scatterBitPlane (vals : List Nat) (bit : Nat) : Nat :=
  foldOrB ((List.range vals.length).map fun lane =>
    if ((vals[lane]?).getD 0).testBit bit then 1 <<< lane else 0)

theorem laneBit_one_shiftLeft (lane k : Nat) :
    laneBit (1 <<< k) lane = decide (k = lane) := by
  rw [Nat.one_shiftLeft]
  exact Nat.testBit_two_pow

theorem laneBit_scatterBitPlane {vals : List Nat} {lane bit : Nat}
    (hl : lane < vals.length) :
    laneBit (scatterBitPlane vals bit) lane = ((vals[lane]?).getD 0).testBit bit := by
  unfold scatterBitPlane
  rw [laneBit_foldOrB, List.any_map]
  cases hb : ((vals[lane]?).getD 0).testBit bit
  · cases hany : ((List.range vals.length).any
      ((fun x => laneBit x lane) ∘ fun lane => if ((vals[lane]?).getD 0).testBit bit = true then 1 <<< lane else 0))
    · rfl
    · rw [List.any_eq_true] at hany
      obtain ⟨k, hk, hbit⟩ := hany
      rw [List.mem_range] at hk
      by_cases hkl : k = lane
      · subst k
        simp [hb] at hbit
        simp [laneBit] at hbit
      · have hpow : laneBit (1 <<< k) lane = false := by
          rw [laneBit_one_shiftLeft]
          simp [hkl]
        cases hv : ((vals[k]?).getD 0).testBit bit
        · simp [hv] at hbit
          simp [laneBit] at hbit
        · simp [hv] at hbit
          rw [hpow] at hbit
          cases hbit
  · rw [List.any_eq_true]
    refine ⟨lane, List.mem_range.mpr hl, ?_⟩
    simp [hb, laneBit_one_shiftLeft]

#print axioms laneBit_scatterBitPlane


def scatterMaskPlanes (vals : List Nat) : List Nat :=
  [scatterBitPlane vals 0,
   scatterBitPlane vals 1,
   scatterBitPlane vals 2,
   scatterBitPlane vals 3,
   scatterBitPlane vals 4,
   scatterBitPlane vals 5,
   scatterBitPlane vals 6,
   scatterBitPlane vals 7,
   scatterBitPlane vals 8,
   scatterBitPlane vals 9,
   scatterBitPlane vals 10,
   scatterBitPlane vals 11,
   scatterBitPlane vals 12]

def scatterColorPlanes (vals : List Nat) : List Nat :=
  [scatterBitPlane vals 0,
   scatterBitPlane vals 1,
   scatterBitPlane vals 2,
   scatterBitPlane vals 3]

theorem laneLineC_scatterMaskPlanes {vals : List Nat} {lane : Nat}
    (hl : lane < vals.length) :
    laneLineC (scatterMaskPlanes vals) lane = decode 13 ((vals[lane]?).getD 0) := by
  ext v
  rw [mem_laneLineC]
  fin_cases v <;>
    simp [decode, scatterMaskPlanes, getN, laneBit_scatterBitPlane (vals := vals) (lane := lane) hl]

theorem encode_laneLineC_scatterMaskPlanes {vals : List Nat} {lane : Nat}
    (hl : lane < vals.length)
    (hmask : ((vals[lane]?).getD 0) < 8192) :
    encode (laneLineC (scatterMaskPlanes vals) lane) = ((vals[lane]?).getD 0) := by
  rw [laneLineC_scatterMaskPlanes hl]
  exact encode_decode hmask

theorem laneColorCB_scatterColorPlanes {vals : List Nat} {lane c : Nat}
    (hl : lane < vals.length)
    (hc : c < 16)
    (hv : ((vals[lane]?).getD 0) = c) :
    laneColorCB (scatterColorPlanes vals) lane = c := by
  unfold laneColorCB scatterColorPlanes
  simp only [getN]
  rw [laneBit_scatterBitPlane (vals := vals) (lane := lane) (bit := 0) hl]
  rw [laneBit_scatterBitPlane (vals := vals) (lane := lane) (bit := 1) hl]
  rw [laneBit_scatterBitPlane (vals := vals) (lane := lane) (bit := 2) hl]
  rw [laneBit_scatterBitPlane (vals := vals) (lane := lane) (bit := 3) hl]
  rw [hv]
  interval_cases c <;> simp [Nat.testBit, bval]

#print axioms laneColorCB_scatterColorPlanes


def batchMaskObjectPlanes (objectMasks : List (List Nat)) : List (List Nat) :=
  objectMasks.map scatterMaskPlanes

def batchScatterColorPlanes (colorVals : List (List Nat)) : List (List Nat) :=
  colorVals.map scatterColorPlanes

theorem batchMask_constructed_alignment
    (objectMasks : List (List Nat)) {lane : Nat}
    (hlens : ∀ i, i < objectMasks.length → lane < (objectMasks.getD i []).length)
    (hbound : ∀ i, i < objectMasks.length →
      ((objectMasks.getD i []).getD lane 0) < 8192) :
    ∀ i, i < objectMasks.length →
      encode (laneLineC ((batchMaskObjectPlanes objectMasks).getD i []) lane) =
        (objectMasks.getD i []).getD lane 0 := by
  intro i hi
  have hlen : i < (batchMaskObjectPlanes objectMasks).length := by
    simp [batchMaskObjectPlanes, hi]
  rw [List.getD_eq_getElem _ [] hlen]
  have hmap : (batchMaskObjectPlanes objectMasks)[i] = scatterMaskPlanes objectMasks[i] := by
    simp [batchMaskObjectPlanes]
  rw [hmap]
  have hd : objectMasks.getD i [] = objectMasks[i] := List.getD_eq_getElem objectMasks [] hi
  rw [← hd]
  exact encode_laneLineC_scatterMaskPlanes (hlens i hi) (hbound i hi)

theorem batchColor_constructed_alignment
    (colorVals : List (List Nat)) {lane : Nat}
    (hlens : ∀ i, i < colorVals.length → lane < (colorVals.getD i []).length)
    (hbound : ∀ i, i < colorVals.length →
      ((colorVals.getD i []).getD lane 0) < 16) :
    ∀ i, i < colorVals.length →
      laneColorCB ((batchScatterColorPlanes colorVals).getD i []) lane =
        (colorVals.getD i []).getD lane 0 := by
  intro i hi
  have hlen : i < (batchScatterColorPlanes colorVals).length := by
    simp [batchScatterColorPlanes, hi]
  rw [List.getD_eq_getElem _ [] hlen]
  have hmap : (batchScatterColorPlanes colorVals)[i] = scatterColorPlanes colorVals[i] := by
    simp [batchScatterColorPlanes]
  rw [hmap]
  have hd : colorVals.getD i [] = colorVals[i] := List.getD_eq_getElem colorVals [] hi
  rw [← hd]
  exact laneColorCB_scatterColorPlanes (hlens i hi) (hbound i hi) rfl

#print axioms batchMask_constructed_alignment
#print axioms batchColor_constructed_alignment

def maskPlanes (width mask : Nat) : List Nat :=
  [if mask.testBit 0 then fullMask width else 0,
   if mask.testBit 1 then fullMask width else 0,
   if mask.testBit 2 then fullMask width else 0,
   if mask.testBit 3 then fullMask width else 0,
   if mask.testBit 4 then fullMask width else 0,
   if mask.testBit 5 then fullMask width else 0,
   if mask.testBit 6 then fullMask width else 0,
   if mask.testBit 7 then fullMask width else 0,
   if mask.testBit 8 then fullMask width else 0,
   if mask.testBit 9 then fullMask width else 0,
   if mask.testBit 10 then fullMask width else 0,
   if mask.testBit 11 then fullMask width else 0,
   if mask.testBit 12 then fullMask width else 0]

def colorPlanesOf (width c : Nat) : List Nat :=
  [if c.testBit 0 then fullMask width else 0,
   if c.testBit 1 then fullMask width else 0,
   if c.testBit 2 then fullMask width else 0,
   if c.testBit 3 then fullMask width else 0]

theorem testBit_constPlane {width lane : Nat} (hl : lane < width) (b : Bool) :
    (if b then fullMask width else 0).testBit lane = b := by
  cases b
  · simp
  · simp only [if_true]
    exact laneBit_fullMask hl

theorem laneLineC_maskPlanes {width lane mask : Nat} (hl : lane < width) :
    laneLineC (maskPlanes width mask) lane = decode 13 mask := by
  ext v
  rw [mem_laneLineC]
  have hf : (fullMask width).testBit lane = true := laneBit_fullMask hl
  cases hb : mask.testBit v.val <;>
    fin_cases v <;> simp [hb, hf, decode, maskPlanes, getN, laneBit]

theorem encode_laneLineC_maskPlanes {width lane mask : Nat} (hl : lane < width)
    (hmask : mask < 8192) :
    encode (laneLineC (maskPlanes width mask) lane) = mask := by
  rw [laneLineC_maskPlanes hl]
  exact encode_decode hmask

theorem laneColorCB_colorPlanesOf {width lane c : Nat} (hl : lane < width)
    (hc : c < 16) :
    laneColorCB (colorPlanesOf width c) lane = c := by
  have hf : (fullMask width).testBit lane = true := laneBit_fullMask hl
  have hf' : (fullMask width >>> lane) % 2 = 1 := by
    simpa [Nat.testBit] using hf
  interval_cases c <;> simp [hf', laneColorCB, colorPlanesOf, getN, laneBit, bval, Nat.testBit]

#print axioms laneColorCB_colorPlanesOf


def objectPlanesOfMasks (width : Nat) (masks : List Nat) : List (List Nat) :=
  masks.map fun mask => maskPlanes width mask

def colorPlanesOfPacked (width count packed : Nat) : List (List Nat) :=
  (List.range count).map fun i => colorPlanesOf width (colorAt packed i)

theorem colorAt_lt_16 (packed i : Nat) : colorAt packed i < 16 := by
  rw [colorAt]
  exact Nat.and_lt_two_pow _ (by decide : 15 < 2^4)

theorem maskPlanes_constructed_alignment {width lane : Nat} (hl : lane < width)
    (masks : List Nat)
    (hbound : ∀ i, i < masks.length → masks.getD i 0 < 8192) :
    ∀ i, i < masks.length →
      encode (laneLineC ((objectPlanesOfMasks width masks).getD i []) lane) =
        masks.getD i 0 := by
  intro i hi
  have hlen : i < (objectPlanesOfMasks width masks).length := by
    simp [objectPlanesOfMasks, hi]
  rw [List.getD_eq_getElem _ [] hlen]
  have hmap : (objectPlanesOfMasks width masks)[i] = maskPlanes width masks[i] := by
    simp [objectPlanesOfMasks]
  rw [hmap]
  have hd : masks.getD i 0 = masks[i] := List.getD_eq_getElem masks 0 hi
  rw [← hd]
  exact encode_laneLineC_maskPlanes hl (hbound i hi)


theorem laneMasks_objectPlanesOfMasks_eq
    {width lane : Nat} (hl : lane < width) (masks : List Nat)
    (hbound : ∀ i, i < masks.length → masks.getD i 0 < 8192) :
    laneMasksOfPlanes (objectPlanesOfMasks width masks) lane = masks := by
  apply List.ext_getElem
  · simp [laneMasksOfPlanes, objectPlanesOfMasks]
  · intro i ha hb
    have hbnd : masks[i] < 8192 := by
      have hd : masks.getD i 0 = masks[i] := List.getD_eq_getElem masks 0 hb
      rw [← hd]
      exact hbound i hb
    simp [laneMasksOfPlanes, objectPlanesOfMasks]
    exact encode_laneLineC_maskPlanes hl hbnd

#print axioms laneMasks_objectPlanesOfMasks_eq

theorem colorPlanes_constructed_alignment {width lane count packed : Nat}
    (hl : lane < width) :
    ∀ i, i < count →
      laneColorCB ((colorPlanesOfPacked width count packed).getD i []) lane =
        colorAt packed i := by
  intro i hi
  have hlen : i < (colorPlanesOfPacked width count packed).length := by
    simp [colorPlanesOfPacked, hi]
  rw [List.getD_eq_getElem _ [] hlen]
  have hmap : (colorPlanesOfPacked width count packed)[i] = colorPlanesOf width (colorAt packed i) := by
    simp [colorPlanesOfPacked]
  rw [hmap]
  exact laneColorCB_colorPlanesOf hl (colorAt_lt_16 packed i)

#print axioms maskPlanes_constructed_alignment
#print axioms colorPlanes_constructed_alignment

def maskLaneAlignmentOK (objs : List (List Nat)) (fixedBlocks : List Nat) (lane : Nat) : Bool :=
  (List.range fixedBlocks.length).all fun i =>
    decide (encode (laneLineC (objs.getD i []) lane) = fixedBlocks.getD i 0)


theorem map_getD_of_lt {α : Type} (l : List α) (d : α) (f : α → Nat) {i : Nat}
    (hi : i < l.length) :
    (l.map f).getD i 0 = f (l.getD i d) := by
  have hm : i < (l.map f).length := by simpa using hi
  rw [List.getD_eq_getElem _ 0 hm]
  rw [List.getD_eq_getElem _ d hi]
  simp

theorem maskLaneAlignmentOK_of_extract_eq
    {objs : List (List Nat)} {fixedBlocks : List Nat} {lane : Nat}
    (hobjlen : objs.length = fixedBlocks.length)
    (hextract : laneMasksOfPlanes objs lane = fixedBlocks) :
    maskLaneAlignmentOK objs fixedBlocks lane = true := by
  rw [maskLaneAlignmentOK, List.all_eq_true]
  intro i hiMem
  apply decide_eq_true
  have hi : i < fixedBlocks.length := List.mem_range.mp hiMem
  have hio : i < objs.length := by
    rw [hobjlen]
    exact hi
  have hc := congrArg (fun l => l.getD i 0) hextract
  rw [laneMasksOfPlanes] at hc
  rw [map_getD_of_lt objs [] (fun pl => encode (laneLineC pl lane)) hio] at hc
  exact hc

#print axioms maskLaneAlignmentOK_of_extract_eq

def colorLaneAlignmentOK (colors : List (List Nat)) (packed : Nat) (count lane : Nat) : Bool :=
  (List.range count).all fun i =>
    decide (laneColorCB (colors.getD i []) lane = colorAt packed i)

theorem maskLaneAlignment_of_OK {objs : List (List Nat)} {fixedBlocks : List Nat} {lane : Nat}
    (h : maskLaneAlignmentOK objs fixedBlocks lane = true) :
    ∀ i, i < fixedBlocks.length →
      encode (laneLineC (objs.getD i []) lane) = fixedBlocks.getD i 0 := by
  rw [maskLaneAlignmentOK, List.all_eq_true] at h
  intro i hi
  exact of_decide_eq_true (h i (List.mem_range.mpr hi))

theorem colorLaneAlignment_of_OK {colors : List (List Nat)} {packed count lane : Nat}
    (h : colorLaneAlignmentOK colors packed count lane = true) :
    ∀ i, i < count →
      laneColorCB (colors.getD i []) lane = colorAt packed i := by
  rw [colorLaneAlignmentOK, List.all_eq_true] at h
  intro i hi
  exact of_decide_eq_true (h i (List.mem_range.mpr hi))

theorem proper_coloring_completeBlocks_of_bitplane_fixed_zero
    {width lane : Nat} (hl : lane < width)
    (objs colors : List (List Nat)) (large : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width) objs colors = 0)
    (hbad : invalidColorsPlane (fullMask width) colors = 0)
    (hobjlen : objs.length = (fixedCompletionSlots large).length)
    (hclen : colors.length = (fixedCompletionSlots large).length)
    (hmask : maskLaneAlignmentOK objs (fixedCompletionSlots large) lane = true)
    (hcolor : colorLaneAlignmentOK colors packed (fixedCompletionSlots large).length lane = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  obtain ⟨c, hc⟩ := proper_coloring_of_bitplane_fixed_zero
    hl objs colors (fixedCompletionSlots large) packed
    hcoll hbad hobjlen hclen
    (maskLaneAlignment_of_OK hmask) (colorLaneAlignment_of_OK hcolor)
  refine ⟨c, ?_⟩
  intro A B hA hB hne hmeet
  apply hc A B ?_ ?_ hne hmeet
  · rw [Finset.mem_image]
    rw [Finset.mem_image] at hA
    obtain ⟨u, hu, rfl⟩ := hA
    exact ⟨u, List.mem_toFinset.mpr
      (mem_fixedCompletionSlots_of_mem_completeBlocks (List.mem_toFinset.mp hu)), rfl⟩
  · rw [Finset.mem_image]
    rw [Finset.mem_image] at hB
    obtain ⟨u, hu, rfl⟩ := hB
    exact ⟨u, List.mem_toFinset.mpr
      (mem_fixedCompletionSlots_of_mem_completeBlocks (List.mem_toFinset.mp hu)), rfl⟩



theorem proper_coloring_completeBlocks_of_bitplane_fixed_zero_extract
    {width lane : Nat} (hl : lane < width)
    (objs colors : List (List Nat)) (large : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width) objs colors = 0)
    (hbad : invalidColorsPlane (fullMask width) colors = 0)
    (hobjlen : objs.length = (fixedCompletionSlots large).length)
    (hclen : colors.length = (fixedCompletionSlots large).length)
    (hextract : laneMasksOfPlanes objs lane = fixedCompletionSlots large)
    (hcolor : colorLaneAlignmentOK colors packed (fixedCompletionSlots large).length lane = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    hl objs colors large packed hcoll hbad hobjlen hclen
    (maskLaneAlignmentOK_of_extract_eq hobjlen hextract) hcolor

theorem proper_coloring_completeBlocks_of_fixed_derived_planes
    {width lane : Nat} (hl : lane < width)
    (bigSlots colors : List (List Nat)) (large : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width)
      (fixedObjectPlanes (fullMask width) bigSlots) colors = 0)
    (hbad : invalidColorsPlane (fullMask width) colors = 0)
    (hobjlen : (fixedObjectPlanes (fullMask width) bigSlots).length =
      (fixedCompletionSlots large).length)
    (hclen : colors.length = (fixedCompletionSlots large).length)
    (hbig : laneMasksOfPlanes bigSlots lane = padLargeSlots large)
    (hcolor : colorLaneAlignmentOK colors packed (fixedCompletionSlots large).length lane = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  exact proper_coloring_completeBlocks_of_bitplane_fixed_zero_extract
    hl (fixedObjectPlanes (fullMask width) bigSlots) colors large packed
    hcoll hbad hobjlen hclen
    (laneMasks_fixedObjectPlanes_eq_fixedCompletionSlots hl hbig) hcolor

#print axioms proper_coloring_completeBlocks_of_bitplane_fixed_zero_extract
#print axioms proper_coloring_completeBlocks_of_fixed_derived_planes

theorem proper_coloring_completeBlocks_of_constructed_planes
    {width lane : Nat} (hl : lane < width)
    (large : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width)
      (objectPlanesOfMasks width (fixedCompletionSlots large))
      (colorPlanesOfPacked width (fixedCompletionSlots large).length packed) = 0)
    (hbad : invalidColorsPlane (fullMask width)
      (colorPlanesOfPacked width (fixedCompletionSlots large).length packed) = 0)
    (hbound : (fixedCompletionSlots large).all (fun m => decide (m < 8192)) = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let masks := fixedCompletionSlots large
  have hboundq : ∀ i, i < masks.length → masks.getD i 0 < 8192 := by
    intro i hi
    rw [List.all_eq_true] at hbound
    have hm : masks.getD i 0 ∈ masks := by
      rw [List.getD_eq_getElem masks 0 hi]
      exact List.getElem_mem hi
    exact of_decide_eq_true (hbound _ hm)
  have hobjlen : (objectPlanesOfMasks width masks).length = masks.length := by
    simp [objectPlanesOfMasks]
  have hclen : (colorPlanesOfPacked width masks.length packed).length = masks.length := by
    simp [colorPlanesOfPacked]
  have hmaskq := maskPlanes_constructed_alignment hl masks hboundq
  have hcolorq := colorPlanes_constructed_alignment (width := width) (count := masks.length) (packed := packed) hl
  have hmaskb : maskLaneAlignmentOK (objectPlanesOfMasks width masks) masks lane = true := by
    rw [maskLaneAlignmentOK, List.all_eq_true]
    intro i hi
    exact decide_eq_true (hmaskq i (List.mem_range.mp hi))
  have hcolorb : colorLaneAlignmentOK (colorPlanesOfPacked width masks.length packed) packed masks.length lane = true := by
    rw [colorLaneAlignmentOK, List.all_eq_true]
    intro i hi
    exact decide_eq_true (hcolorq i (List.mem_range.mp hi))
  exact proper_coloring_completeBlocks_of_bitplane_fixed_zero
    hl (objectPlanesOfMasks width masks) (colorPlanesOfPacked width masks.length packed) large packed
    hcoll hbad hobjlen hclen hmaskb hcolorb


theorem proper_coloring_completeBlocks_of_batch_scatter_planes
    {width lane : Nat} (hl : lane < width)
    (objectMasks colorVals : List (List Nat)) (large : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width)
      (batchMaskObjectPlanes objectMasks) (batchScatterColorPlanes colorVals) = 0)
    (hbad : invalidColorsPlane (fullMask width)
      (batchScatterColorPlanes colorVals) = 0)
    (hobjlen : objectMasks.length = (fixedCompletionSlots large).length)
    (hclen : colorVals.length = (fixedCompletionSlots large).length)
    (hobjlanes : ∀ i, i < objectMasks.length → lane < (objectMasks.getD i []).length)
    (hcolorlanes : ∀ i, i < colorVals.length → lane < (colorVals.getD i []).length)
    (hobjbound : ∀ i, i < objectMasks.length →
      ((objectMasks.getD i []).getD lane 0) < 8192)
    (hcolorbound : ∀ i, i < colorVals.length →
      ((colorVals.getD i []).getD lane 0) < 16)
    (hobjdata : ∀ i, i < objectMasks.length →
      (objectMasks.getD i []).getD lane 0 = (fixedCompletionSlots large).getD i 0)
    (hcolordata : ∀ i, i < colorVals.length →
      (colorVals.getD i []).getD lane 0 = colorAt packed i) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let objs := batchMaskObjectPlanes objectMasks
  let colors := batchScatterColorPlanes colorVals
  have hm0 := batchMask_constructed_alignment objectMasks hobjlanes hobjbound
  have hc0 := batchColor_constructed_alignment colorVals hcolorlanes hcolorbound
  have hmq : ∀ i, i < (fixedCompletionSlots large).length →
      encode (laneLineC (objs.getD i []) lane) = (fixedCompletionSlots large).getD i 0 := by
    intro i hi
    have hi0 : i < objectMasks.length := by omega
    have hl0 : objs.length = objectMasks.length := by simp [objs, batchMaskObjectPlanes]
    have hm := hm0 i hi0
    have hd := hobjdata i hi0
    rw [← hd]
    exact hm
  have hcq : ∀ i, i < (fixedCompletionSlots large).length →
      laneColorCB (colors.getD i []) lane = colorAt packed i := by
    intro i hi
    have hi0 : i < colorVals.length := by omega
    have hc := hc0 i hi0
    have hd := hcolordata i hi0
    rw [← hd]
    exact hc
  have hobjlen2 : objs.length = (fixedCompletionSlots large).length := by
    simp [objs, batchMaskObjectPlanes, hobjlen]
  have hclen2 : colors.length = (fixedCompletionSlots large).length := by
    simp [colors, batchScatterColorPlanes, hclen]
  have hmaskb : maskLaneAlignmentOK objs (fixedCompletionSlots large) lane = true := by
    rw [maskLaneAlignmentOK, List.all_eq_true]
    intro i hi
    exact decide_eq_true (hmq i (List.mem_range.mp hi))
  have hcolorb : colorLaneAlignmentOK colors packed (fixedCompletionSlots large).length lane = true := by
    rw [colorLaneAlignmentOK, List.all_eq_true]
    intro i hi
    exact decide_eq_true (hcq i (List.mem_range.mp hi))
  exact proper_coloring_completeBlocks_of_bitplane_fixed_zero
    hl objs colors large packed hcoll hbad hobjlen2 hclen2 hmaskb hcolorb


def objLaneDataOK (objectMasks : List (List Nat)) (fixedBlocks : List Nat) (lane : Nat) : Bool :=
  (List.range objectMasks.length).all fun i =>
    decide (lane < (objectMasks.getD i []).length) &&
    decide (((objectMasks.getD i []).getD lane 0) < 8192) &&
    decide ((objectMasks.getD i []).getD lane 0 = fixedBlocks.getD i 0)

def colorLaneDataOK (colorVals : List (List Nat)) (packed count lane : Nat) : Bool :=
  (List.range colorVals.length).all fun i =>
    decide (lane < (colorVals.getD i []).length) &&
    decide (((colorVals.getD i []).getD lane 0) < 16) &&
    decide ((colorVals.getD i []).getD lane 0 = colorAt packed i)

theorem objLaneData_of_OK {objectMasks : List (List Nat)} {fixedBlocks : List Nat} {lane : Nat}
    (h : objLaneDataOK objectMasks fixedBlocks lane = true) :
    (∀ i, i < objectMasks.length → lane < (objectMasks.getD i []).length) ∧
    (∀ i, i < objectMasks.length → ((objectMasks.getD i []).getD lane 0) < 8192) ∧
    (∀ i, i < objectMasks.length →
      (objectMasks.getD i []).getD lane 0 = fixedBlocks.getD i 0) := by
  rw [objLaneDataOK, List.all_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hh := h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1.1
  · intro i hi
    have hh := h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1.2
  · intro i hi
    have hh := h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.2

theorem colorLaneData_of_OK {colorVals : List (List Nat)} {packed count lane : Nat}
    (h : colorLaneDataOK colorVals packed count lane = true) :
    (∀ i, i < colorVals.length → lane < (colorVals.getD i []).length) ∧
    (∀ i, i < colorVals.length → ((colorVals.getD i []).getD lane 0) < 16) ∧
    (∀ i, i < colorVals.length →
      (colorVals.getD i []).getD lane 0 = colorAt packed i) := by
  rw [colorLaneDataOK, List.all_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hh := h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1.1
  · intro i hi
    have hh := h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1.2
  · intro i hi
    have hh := h i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.2

theorem proper_coloring_completeBlocks_of_batch_scatter_planes_checked
    {width lane : Nat} (hl : lane < width)
    (objectMasks colorVals : List (List Nat)) (large : List Nat) (packed : Nat)
    (hcoll : pairwiseCollisionPlane (fullMask width)
      (batchMaskObjectPlanes objectMasks) (batchScatterColorPlanes colorVals) = 0)
    (hbad : invalidColorsPlane (fullMask width)
      (batchScatterColorPlanes colorVals) = 0)
    (hobjlen : objectMasks.length = (fixedCompletionSlots large).length)
    (hclen : colorVals.length = (fixedCompletionSlots large).length)
    (hobjdata : objLaneDataOK objectMasks (fixedCompletionSlots large) lane = true)
    (hcolordata : colorLaneDataOK colorVals packed (fixedCompletionSlots large).length lane = true) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  obtain ⟨hol, hob, hod⟩ := objLaneData_of_OK hobjdata
  obtain ⟨hcl, hcb, hcd⟩ := colorLaneData_of_OK hcolordata
  exact proper_coloring_completeBlocks_of_batch_scatter_planes
    hl objectMasks colorVals large packed hcoll hbad hobjlen hclen
    hol hcl hob hcb hod hcd

#print axioms proper_coloring_completeBlocks_of_batch_scatter_planes_checked

#print axioms proper_coloring_completeBlocks_of_batch_scatter_planes

#print axioms proper_coloring_completeBlocks_of_constructed_planes

#print axioms proper_coloring_completeBlocks_of_bitplane_fixed_zero

#print axioms proper_coloring_of_bitplane_fixed_zero

#print axioms colorCertificateOK_of_bitplane_fixed_zero

#print axioms indexedDisjoint_of_bitplane_fixed_zero

#print axioms inter_empty_of_pairCollision_false

#print axioms pairCollision_false_of_zero
#print axioms invalidColor_lt13_of_zero

#print axioms laneBit_pairCollision

end BitplaneFixedColoringReflection
