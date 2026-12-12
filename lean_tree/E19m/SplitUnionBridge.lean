import E19m.SplitBridge
import Mathlib.Data.Nat.Bitwise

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

#print axioms unionColorCertificate_imp_colorCertificate
#print axioms proper_coloring_completeBlocks_of_unionCertificateOK

end E19Split
