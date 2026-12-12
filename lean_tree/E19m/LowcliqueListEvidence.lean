import E19m.LowcliqueForwardReflection

/-!
# List-level positive evidence validators for lowclique forward certificates

These validators intentionally expose simple finite evidence.  They are semantic bridges
for the compact transition checker; no negative coloring/iso-completeness direction is used.
-/

open Finset E19Atomic E19AtomicMask E19Sat
open E19LowcliqueForwardReflection

namespace E19LowcliqueListEvidence

/-- Number of row masks containing vertex bit `v`. -/
def incidenceCount (row : List Nat) (v : Nat) : Nat :=
  (row.filter fun m => m.testBit v).length

/-- Explicit replication-cap breach witness: more than five row blocks contain bit `v`. -/
def repBreachOK (row : List Nat) (v : Nat) : Bool :=
  decide (v < 13) && decide (5 < incidenceCount row v)

theorem decode_mem_iff_testBit {m v : Nat} (hv : v < 13) :
    (⟨v, hv⟩ : Fin 13) ∈ decode 13 m ↔ m.testBit v = true := by
  simp [decode]

theorem decode_inj_on_row {row : List Nat}
    (hb : ∀ m ∈ row, m < 8192) :
    Set.InjOn (decode 13) (row.toFinset : Set Nat) := by
  intro x hx y hy hxy
  have hxb := hb x (List.mem_toFinset.mp hx)
  have hyb := hb y (List.mem_toFinset.mp hy)
  have henc : encode (decode 13 x) = encode (decode 13 y) := congrArg encode hxy
  rw [encode_decode hxb, encode_decode hyb] at henc
  exact henc

theorem filter_card_le_semantic_incidence {row : List Nat} {v : Nat}
    (hv : v < 13)
    (hnd : row.Nodup)
    (hb : ∀ m ∈ row, m < 8192) :
    incidenceCount row v ≤
      ((stateOfMasks row).filter fun B => (⟨v,hv⟩ : Fin 13) ∈ B).card := by
  classical
  let p : Nat → Bool := fun m => m.testBit v
  let S : Finset Nat := (row.filter p).toFinset
  have hsub : S.image (decode 13) ⊆ (stateOfMasks row).filter fun B => (⟨v,hv⟩ : Fin 13) ∈ B := by
    intro B hB
    rw [Finset.mem_image] at hB
    rcases hB with ⟨m, hmS, rfl⟩
    have hmrow0 : m ∈ row.filter p := List.mem_toFinset.mp hmS
    have hmrow : m ∈ row := List.mem_of_mem_filter hmrow0
    have hpm : p m = true := by
      exact (List.mem_filter.mp hmrow0).2
    rw [Finset.mem_filter]
    constructor
    · rw [mem_stateOfMasks]
      exact ⟨m, hmrow, rfl⟩
    · exact (decode_mem_iff_testBit (m := m) hv).mpr hpm
  have hinj : Set.InjOn (decode 13) (S : Set Nat) := by
    intro x hx y hy hxy
    apply decode_inj_on_row hb
    · exact List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp hx))
    · exact List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp hy))
    · exact hxy
  have himgcard : (S.image (decode 13)).card = S.card :=
    Finset.card_image_of_injOn hinj
  have hle := Finset.card_le_card hsub
  rw [himgcard] at hle
  have hnodupf : (row.filter p).Nodup := hnd.filter p
  have hcardS : S.card = (row.filter p).length :=
    List.toFinset_card_of_nodup hnodupf
  rw [hcardS] at hle
  exact hle

theorem repBreachOK_sound {row : List Nat} {v : Nat}
    (hnd : row.Nodup)
    (hb : ∀ m ∈ row, m < 8192)
    (h : repBreachOK row v = true) :
    ∃ x : Fin 13, 5 < ((stateOfMasks row).filter fun B => x ∈ B).card := by
  classical
  simp only [repBreachOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, hcnt⟩ := h
  refine ⟨⟨v,hv⟩, ?_⟩
  exact lt_of_lt_of_le hcnt (filter_card_le_semantic_incidence hv hnd hb)

theorem repBreachOK_not_forwardViable {row : List Nat} {v : Nat}
    (hnd : row.Nodup)
    (hb : ∀ m ∈ row, m < 8192)
    (h : repBreachOK row v = true) :
    ¬ ForwardGeneratorViable (stateOfMasks row) := by
  obtain ⟨x,hx⟩ := repBreachOK_sound hnd hb h
  exact not_forwardGeneratorViable_of_replicationBreach (v := x) hx


/-- Number of other row masks intersecting mask `m`.  This list count is a lower bound
for the semantic intersection degree whenever row masks are distinct and bounded. -/
def degreeCount (row : List Nat) (m : Nat) : Nat :=
  (row.filter fun x => decide (x ≠ m) && ((m &&& x) != 0)).length

/-- Explicit low-degree witness, with the block identified by row index. -/
def degBreachOK (row : List Nat) (cost i : Nat) : Bool :=
  let r := min (11 - row.length) ((23 - cost) / 2)
  decide (i < row.length) &&
    decide (degreeCount row (row.getD i 0) + r < 5)

theorem decode_inter_nonempty_of_and_ne_zero {m x : Nat}
    (hm : m < 8192) (hx : x < 8192) (h : m &&& x ≠ 0) :
    ((decode 13 m) ∩ (decode 13 x)).Nonempty := by
  have hne : m &&& x ≠ 0 := h
  have henc : (encode (decode 13 m) &&& encode (decode 13 x)) ≠ 0 := by
    rw [encode_decode hm, encode_decode hx]
    exact hne
  exact (inter_nonzero_iff (decode 13 m) (decode 13 x)).mp henc

theorem and_ne_zero_of_decode_inter_nonempty {m x : Nat}
    (hm : m < 8192) (hx : x < 8192)
    (h : ((decode 13 m) ∩ (decode 13 x)).Nonempty) :
    m &&& x ≠ 0 := by
  have henc : (encode (decode 13 m) &&& encode (decode 13 x)) ≠ 0 :=
    (inter_nonzero_iff (decode 13 m) (decode 13 x)).mpr h
  rwa [encode_decode hm, encode_decode hx] at henc

theorem semantic_degree_le_degreeCount {row : List Nat} {i : Nat}
    (hi : i < row.length)
    (hb : ∀ x ∈ row, x < 8192) :
    intersectionDegree (stateOfMasks row) (decode 13 (row.getD i 0)) ≤
      degreeCount row (row.getD i 0) := by
  classical
  let m := row.getD i 0
  let p : Nat → Bool := fun x => decide (x ≠ m) && ((m &&& x) != 0)
  let S : Finset Nat := (row.filter p).toFinset
  have hmrow : m ∈ row := by
    have hmrow0 : row.getD i 0 ∈ row := by
      rw [List.getD_eq_getElem row 0 hi]
      exact List.getElem_mem hi
    simpa [m] using hmrow0
  have hmb : m < 8192 := hb m hmrow
  have hsub :
      ((stateOfMasks row).erase (decode 13 m)).filter (fun B => ((decode 13 m) ∩ B).Nonempty) ⊆
        S.image (decode 13) := by
    intro B hB
    rw [Finset.mem_filter, Finset.mem_erase] at hB
    obtain ⟨⟨hBne, hBrow⟩, hinter⟩ := hB
    rw [mem_stateOfMasks] at hBrow
    rcases hBrow with ⟨x, hxrow, hxdec⟩
    subst B
    have hxb : x < 8192 := hb x hxrow
    have hxne : x ≠ m := by
      intro hxm
      subst x
      exact hBne rfl
    have hbit : m &&& x ≠ 0 :=
      and_ne_zero_of_decode_inter_nonempty hmb hxb hinter
    have hxin : x ∈ row.filter p := by
      rw [List.mem_filter]
      constructor
      · exact hxrow
      · simp [p, hxne, hbit]
    rw [Finset.mem_image]
    exact ⟨x, List.mem_toFinset.mpr hxin, rfl⟩
  have hle := Finset.card_le_card hsub
  have himage : (S.image (decode 13)).card ≤ S.card := Finset.card_image_le
  have hcardS : S.card ≤ (row.filter p).length := List.toFinset_card_le (row.filter p)
  have := hle.trans (himage.trans hcardS)
  simpa [m, intersectionDegree, neighborBlocks, degreeCount, p] using this


theorem degBreachOK_sound {row : List Nat} {cost i : Nat}
    (hnd : row.Nodup)
    (hb : ∀ x ∈ row, x < 8192)
    (hcost : E19Sat.costF (stateOfMasks row) = cost)
    (hlen : row.length = (stateOfMasks row).card)
    (h : degBreachOK row cost i = true) :
    ∃ A ∈ stateOfMasks row,
      intersectionDegree (stateOfMasks row) A + remainingCapacity (stateOfMasks row) < 5 := by
  classical
  simp only [degBreachOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hi, hcnt⟩ := h
  let A := decode 13 (row.getD i 0)
  have hA : A ∈ stateOfMasks row := by
    rw [mem_stateOfMasks]
    exact ⟨row.getD i 0, by
      rw [List.getD_eq_getElem row 0 hi]
      exact List.getElem_mem hi, rfl⟩
  refine ⟨A, hA, ?_⟩
  have hle := semantic_degree_le_degreeCount (row := row) (i := i) hi hb
  have hcap : min (11 - row.length) ((23 - cost) / 2) = remainingCapacity (stateOfMasks row) := by
    rw [remainingCapacity, hlen, hcost]
  rw [hcap] at hcnt
  change intersectionDegree (stateOfMasks row) (decode 13 (row.getD i 0)) + remainingCapacity (stateOfMasks row) < 5
  omega

theorem degBreachOK_not_forwardViable {row : List Nat} {cost i : Nat}
    (hnd : row.Nodup)
    (hb : ∀ x ∈ row, x < 8192)
    (hcost : E19Sat.costF (stateOfMasks row) = cost)
    (hlen : row.length = (stateOfMasks row).card)
    (h : degBreachOK row cost i = true) :
    ¬ ForwardGeneratorViable (stateOfMasks row) := by
  obtain ⟨A,hA,hbad⟩ := degBreachOK_sound hnd hb hcost hlen h
  exact not_forwardGeneratorViable_of_degreeBreach hA hbad


/-- Explicit disconnection witness.  `inside` is the mask list of one side of a split;
the validator requires at least one row block outside it and no crossing intersection. -/
def connBreachOK (row inside : List Nat) : Bool :=
  decide (inside ≠ []) &&
  inside.all (fun a => decide (a ∈ row)) &&
  row.any (fun b => !inside.contains b) &&
  inside.all (fun a => row.all fun b =>
    inside.contains b || ((a &&& b) == 0))

theorem connBreachOK_sound {row inside : List Nat}
    (hb : ∀ x ∈ row, x < 8192)
    (h : connBreachOK row inside = true) :
    ¬ NoSplitConnected (stateOfMasks row) := by
  classical
  simp only [connBreachOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hneinside, hsubin⟩, houtany⟩, hcross⟩ := h
  intro hconn
  let U : E19E2E.Fam := inside.toFinset.image (decode 13)
  have hUsub : U ⊆ stateOfMasks row := by
    intro A hA
    rw [Finset.mem_image] at hA
    rcases hA with ⟨a, ha, rfl⟩
    have ha0 : a ∈ inside := List.mem_toFinset.mp ha
    have harow : a ∈ row := hsubin a ha0
    rw [mem_stateOfMasks]
    exact ⟨a, harow, rfl⟩
  have hUnonempty : U.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil inside hneinside
    refine ⟨decode 13 a, ?_⟩
    rw [Finset.mem_image]
    exact ⟨a, List.mem_toFinset.mpr ha, rfl⟩
  have hout : ∃ b ∈ row, b ∉ inside := by
    rcases List.any_eq_true.mp houtany with ⟨b, hbrow, hbnot⟩
    refine ⟨b, hbrow, ?_⟩
    intro hb
    have hc : inside.contains b = true := List.contains_iff_mem.mpr hb
    rw [hc] at hbnot
    contradiction
  rcases hout with ⟨b0, hb0row, hb0notin⟩
  have hb0F : decode 13 b0 ∈ stateOfMasks row := by
    rw [mem_stateOfMasks]
    exact ⟨b0, hb0row, rfl⟩
  have hb0notU : decode 13 b0 ∉ U := by
    intro hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨a, ha, hdeq⟩
    have ha0 : a ∈ inside := List.mem_toFinset.mp ha
    have harow : a ∈ row := hsubin a ha0
    have hinj := decode_inj_on_row hb
    have hab : b0 = a := by
      apply hinj
      · exact List.mem_toFinset.mpr hb0row
      · exact List.mem_toFinset.mpr harow
      · exact hdeq.symm
    exact hb0notin (hab ▸ ha0)
  have hUneq : U ≠ stateOfMasks row := by
    intro hEq
    have : decode 13 b0 ∈ U := by
      rw [hEq]
      exact hb0F
    exact hb0notU this
  obtain ⟨A, hAU, B, hBdiff, hcrossne⟩ := hconn U hUsub hUnonempty hUneq
  rw [Finset.mem_sdiff] at hBdiff
  obtain ⟨hBF, hBnotU⟩ := hBdiff
  rw [Finset.mem_image] at hAU
  rcases hAU with ⟨a, haU, haA⟩
  have ha0 : a ∈ inside := List.mem_toFinset.mp haU
  rw [mem_stateOfMasks] at hBF
  rcases hBF with ⟨b, hbrow, hbB⟩
  subst A
  subst B
  have hbnotin : b ∉ inside := by
    intro hb
    apply hBnotU
    rw [Finset.mem_image]
    exact ⟨b, List.mem_toFinset.mpr hb, rfl⟩
  have halla := hcross a ha0 b hbrow
  have hcontains : inside.contains b = false := by
    rw [Bool.eq_false_iff]
    intro hc
    exact hbnotin (List.contains_iff_mem.mp hc)
  rw [hcontains] at halla
  simp only [Bool.false_or, beq_iff_eq] at halla
  have haB : a < 8192 := hb a (hsubin a ha0)
  have hbBnd : b < 8192 := hb b hbrow
  have hzero : a &&& b = 0 := halla
  have hnotinter : ¬ ((decode 13 a) ∩ (decode 13 b)).Nonempty := by
    intro hn
    have hne := (inter_nonzero_iff (decode 13 a) (decode 13 b)).mpr hn
    rw [encode_decode haB, encode_decode hbBnd] at hne
    exact hne hzero
  exact hnotinter hcrossne

theorem row_nonempty_of_connBreach {row inside : List Nat}
    (h : connBreachOK row inside = true) :
    (stateOfMasks row).Nonempty := by
  classical
  simp only [connBreachOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hnil, hsubin⟩, -⟩, -⟩ := h
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil inside hnil
  have harow : a ∈ row := hsubin a ha
  refine ⟨decode 13 a, ?_⟩
  rw [mem_stateOfMasks]
  exact ⟨a, harow, rfl⟩

theorem connBreachOK_not_forwardViable {row inside : List Nat}
    (hb : ∀ x ∈ row, x < 8192)
    (h : connBreachOK row inside = true) :
    ¬ ForwardGeneratorViable (stateOfMasks row) := by
  have hns := connBreachOK_sound hb h
  apply not_forwardGeneratorViable_of_not_insertionConnected
  intro hi
  exact hns ((insertionConnected_iff_noSplitConnected (row_nonempty_of_connBreach h)).mp hi)


/-- Explicit six pairwise-intersecting row masks.  This is semantic evidence for a
shadow-`K6` violation; indices/compact packing can be unfolded into this form. -/
def k6BreachOK (row bs : List Nat) : Bool :=
  decide (bs.length = 6) &&
  decide bs.Nodup &&
  bs.all (fun a => decide (a ∈ row)) &&
  bs.all (fun a => bs.all fun b => (a == b) || ((a &&& b) != 0))

theorem k6BreachOK_sound {row bs : List Nat}
    (hbrow : ∀ x ∈ row, x < 8192)
    (h : k6BreachOK row bs = true) :
    ∃ S : E19E2E.Fam, S ⊆ stateOfMasks row ∧ S.card = 6 ∧ PairwiseIntersecting S := by
  classical
  simp only [k6BreachOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hnd⟩, hsub⟩, hpw⟩ := h
  let S : E19E2E.Fam := bs.toFinset.image (decode 13)
  have hbbs : ∀ x ∈ bs, x < 8192 := by
    intro x hx
    exact hbrow x (hsub x hx)
  have hinj : Set.InjOn (decode 13) (bs.toFinset : Set Nat) := by
    intro x hx y hy hxy
    have hxb : x < 8192 := hbbs x (List.mem_toFinset.mp hx)
    have hyb : y < 8192 := hbbs y (List.mem_toFinset.mp hy)
    have henc : encode (decode 13 x) = encode (decode 13 y) := congrArg encode hxy
    rw [encode_decode hxb, encode_decode hyb] at henc
    exact henc
  refine ⟨S, ?_, ?_, ?_⟩
  · intro A hA
    rw [Finset.mem_image] at hA
    rcases hA with ⟨a, ha, rfl⟩
    have ha0 : a ∈ bs := List.mem_toFinset.mp ha
    rw [mem_stateOfMasks]
    exact ⟨a, hsub a ha0, rfl⟩
  · rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd, hlen]
  · intro A hA B hB hne
    rw [Finset.mem_image] at hA hB
    rcases hA with ⟨a, ha, rfl⟩
    rcases hB with ⟨b, hb, rfl⟩
    have ha0 : a ∈ bs := List.mem_toFinset.mp ha
    have hb0 : b ∈ bs := List.mem_toFinset.mp hb
    have habne : a ≠ b := by
      intro hab
      subst b
      exact hne rfl
    have hp := hpw a ha0 b hb0
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hp
    rcases hp with heq | hbit
    · exact False.elim (habne heq)
    · have haB : a < 8192 := hbbs a ha0
      have hbB : b < 8192 := hbbs b hb0
      have henc : (encode (decode 13 a) &&& encode (decode 13 b)) ≠ 0 := by
        rw [encode_decode haB, encode_decode hbB]
        exact hbit
      exact (inter_nonzero_iff (decode 13 a) (decode 13 b)).mp henc

theorem k6BreachOK_not_forwardViable {row bs : List Nat}
    (hbrow : ∀ x ∈ row, x < 8192)
    (h : k6BreachOK row bs = true) :
    ¬ ForwardGeneratorViable (stateOfMasks row) := by
  exact not_forwardGeneratorViable_of_pairwiseSix (k6BreachOK_sound hbrow h)


theorem wfBlocks_bounds {row : List Nat} (hwf : wfBlocks row = true) :
    ∀ x ∈ row, x < 8192 := by
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  exact hwf.1

theorem wfBlocks_nodup {row : List Nat} (hwf : wfBlocks row = true) :
    row.Nodup := by
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  exact hwf.2

theorem length_stateOfMasks_of_wf {row : List Nat} (hwf : wfBlocks row = true) :
    row.length = (stateOfMasks row).card := by
  classical
  have hb := wfBlocks_bounds hwf
  have hnd := wfBlocks_nodup hwf
  rw [stateOfMasks_eq_image, Finset.card_image_of_injOn (decode_inj_on_row hb),
    List.toFinset_card_of_nodup hnd]

theorem costL_stateOfMasks_of_wf {row : List Nat} (hwf : wfBlocks row = true) :
    costL row = E19Sat.costF (stateOfMasks row) := by
  rw [stateOfMasks_eq_image]
  exact E19Sat.costL_eq hwf

theorem degBreachOK_not_forwardViable_wf {row : List Nat} {i : Nat}
    (hwf : wfBlocks row = true)
    (h : degBreachOK row (costL row) i = true) :
    ¬ ForwardGeneratorViable (stateOfMasks row) := by
  exact degBreachOK_not_forwardViable (wfBlocks_nodup hwf) (wfBlocks_bounds hwf)
    (costL_stateOfMasks_of_wf hwf).symm (length_stateOfMasks_of_wf hwf) h

theorem repBreachOK_not_forwardViable_wf {row : List Nat} {v : Nat}
    (hwf : wfBlocks row = true)
    (h : repBreachOK row v = true) :
    ¬ ForwardGeneratorViable (stateOfMasks row) := by
  exact repBreachOK_not_forwardViable (wfBlocks_nodup hwf) (wfBlocks_bounds hwf) h

theorem connBreachOK_not_forwardViable_wf {row inside : List Nat}
    (hwf : wfBlocks row = true)
    (h : connBreachOK row inside = true) :
    ¬ ForwardGeneratorViable (stateOfMasks row) := by
  exact connBreachOK_not_forwardViable (wfBlocks_bounds hwf) h

theorem k6BreachOK_not_forwardViable_wf {row bs : List Nat}
    (hwf : wfBlocks row = true)
    (h : k6BreachOK row bs = true) :
    ¬ ForwardGeneratorViable (stateOfMasks row) := by
  exact k6BreachOK_not_forwardViable (wfBlocks_bounds hwf) h


/-- Positive low-color witness at the exact chromatic-horizon bound.  This is not a
negative colorability proof: the groups themselves are checked as a coloring witness. -/
def lowColorBreachOK (row : List Nat) (cost : Nat) (groups : List (List Nat)) : Bool :=
  let r := min (11 - row.length) ((23 - cost) / 2)
  decide (r < 5) && largeRowColorOK (5 - r) row groups

theorem lowColorBreachOK_not_forwardViable {row : List Nat} {cost : Nat} {groups : List (List Nat)}
    (hcost : E19Sat.costF (stateOfMasks row) = cost)
    (hlen : row.length = (stateOfMasks row).card)
    (h : lowColorBreachOK row cost groups = true) :
    ¬ ForwardGeneratorViable (stateOfMasks row) := by
  classical
  simp only [lowColorBreachOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hr, hcol⟩ := h
  have hcap : min (11 - row.length) ((23 - cost) / 2) = remainingCapacity (stateOfMasks row) := by
    rw [remainingCapacity, hlen, hcost]
  rw [hcap] at hr hcol
  exact not_forwardGeneratorViable_of_lowColorable hr (largeRowColorOK_sound hcol)

theorem lowColorBreachOK_not_forwardViable_wf {row : List Nat} {groups : List (List Nat)}
    (hwf : wfBlocks row = true)
    (h : lowColorBreachOK row (costL row) groups = true) :
    ¬ ForwardGeneratorViable (stateOfMasks row) := by
  exact lowColorBreachOK_not_forwardViable (costL_stateOfMasks_of_wf hwf).symm
    (length_stateOfMasks_of_wf hwf) h

#check List.mem_of_mem_filter
#check List.mem_filter
#print axioms repBreachOK_not_forwardViable
#print axioms degBreachOK_not_forwardViable
#print axioms connBreachOK_not_forwardViable
#print axioms k6BreachOK_not_forwardViable
#print axioms degBreachOK_not_forwardViable_wf
#print axioms repBreachOK_not_forwardViable_wf
#print axioms connBreachOK_not_forwardViable_wf
#print axioms k6BreachOK_not_forwardViable_wf
#print axioms lowColorBreachOK_not_forwardViable_wf

end E19LowcliqueListEvidence
