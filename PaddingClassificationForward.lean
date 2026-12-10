import Mathlib

/-!
Kernel-checkable finite private-padding classification for the ten PBD(6) types.

Designs and padding vectors are encoded as six-bit natural masks/lists.  The checker scans all
`5^6` raw padding vectors, filters by the block-size bounds `3≤d_i+p_i≤5`, cost/support
viability, and positively checks that every survivor is in the automorphism orbit of one of the
tabulated representatives.  This file is a proof artifact scaffold: later integration only needs
the decoding lemmas connecting these masks to incidence types.
-/

namespace E19PaddingClassify

def bit (m i : ℕ) : ℕ := (m >>> i) &&& 1

def deg (design : List ℕ) (i : ℕ) : ℕ :=
  (design.map fun m => bit m i).sum

def choose2m1 (s : ℕ) : ℕ := s*(s-1)/2 - 1

theorem choose2m1_eq_choose_two_sub_one (s : ℕ) :
    choose2m1 s = s.choose 2 - 1 := by
  rw [choose2m1, Nat.choose_two_right]

def cost (degs pad : List ℕ) : ℕ :=
  ((degs.zip pad).map fun dp => choose2m1 (dp.1+dp.2)).sum

def validBounds (degs pad : List ℕ) : Bool :=
  (degs.zip pad).all fun dp =>
    decide (max 0 (3 - dp.1) ≤ dp.2) && decide (dp.1 + dp.2 ≤ 5)

def viable (design degs pad : List ℕ) : Bool :=
  validBounds degs pad &&
  let c := cost degs pad
  let sup := design.length + pad.sum
  decide (c ≤ 23) && decide (sup ≤ 13) && decide (sup + 3*((23-c)/2) ≥ 12)

def imageMask (p : List ℕ) (m : ℕ) : ℕ :=
  (bit m 0 <<< p.getD 0 0) ||| (bit m 1 <<< p.getD 1 0) |||
  (bit m 2 <<< p.getD 2 0) ||| (bit m 3 <<< p.getD 3 0) |||
  (bit m 4 <<< p.getD 4 0) ||| (bit m 5 <<< p.getD 5 0)

def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat (xs : List ℕ) : List ℕ := xs.foldr insertNat []

def isAuto (design : List ℕ) (p : List ℕ) : Bool :=
  sortNat (design.map (imageMask p)) == sortNat design

def posOfNat (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => if x = y then 0 else posOfNat x ys + 1

/-- Forward action of a coordinate permutation on padding values.  If `p` maps old
block label `i` to new label `p[i]`, the new padding at `p[i]` is the old padding at `i`. -/
def actPad (pad p : List ℕ) : List ℕ :=
  [pad.getD (posOfNat 0 p) 0, pad.getD (posOfNat 1 p) 0, pad.getD (posOfNat 2 p) 0,
   pad.getD (posOfNat 3 p) 0, pad.getD (posOfNat 4 p) 0, pad.getD (posOfNat 5 p) 0]

def perms6 : List (List ℕ) := [0,1,2,3,4,5].permutations

def autosOf (design : List ℕ) : List (List ℕ) :=
  perms6.filter (isAuto design)

def orbitOK (autos : List (List ℕ)) (reps : List (List ℕ)) (pad : List ℕ) : Bool :=
  autos.any fun p => reps.any (fun r => actPad pad p == r)


def rangeNat (lo hi : ℕ) : List ℕ :=
  (List.range (hi + 1 - lo)).map fun x => lo + x

def cartesian : List (List ℕ) → List (List ℕ)
  | [] => [[]]
  | xs :: xss =>
    xs.flatMap fun x => (cartesian xss).map fun tail => x :: tail

def padsFor (degs : List ℕ) : List (List ℕ) :=
  cartesian (degs.map fun d => rangeNat (3-d) (5-d))

/-- Positive completeness of Cartesian enumeration: pointwise range membership is enough
for a vector to occur in the Cartesian product. -/
theorem mem_cartesian_of_zip :
    ∀ (xss : List (List ℕ)) (xs : List ℕ),
      xs.length = xss.length →
      (∀ z ∈ xss.zip xs, z.2 ∈ z.1) →
      xs ∈ cartesian xss
  | [], xs, hlen, hmem => by
    have hxs : xs = [] := by
      cases xs <;> simp at hlen ⊢
    rw [hxs]
    simp [cartesian]
  | a :: xss, xs, hlen, hmem => by
    cases xs with
    | nil => simp at hlen
    | cons x tail =>
      have hxa : x ∈ a := by
        have hz : (a, x) ∈ (a :: xss).zip (x :: tail) := by simp
        exact hmem (a, x) hz
      have htailmem : tail ∈ cartesian xss := by
        apply mem_cartesian_of_zip xss tail
        · simpa using congrArg Nat.pred hlen
        · intro z hz
          apply hmem z
          simp [hz]
      unfold cartesian
      refine List.mem_flatMap.mpr ⟨x, hxa, ?_⟩
      exact List.mem_map.mpr ⟨tail, htailmem, rfl⟩


theorem insertNat_perm (x : ℕ) :
    ∀ xs : List ℕ, List.Perm (x :: xs) (insertNat x xs)
  | [] => by simp [insertNat]
  | y :: ys => by
    unfold insertNat
    by_cases hxy : x ≤ y
    · simp [hxy]
    · simp [hxy]
      exact (List.Perm.swap y x ys).trans ((insertNat_perm x ys).cons y)

theorem sortNat_perm (xs : List ℕ) : List.Perm xs (sortNat xs) := by
  induction xs with
  | nil => simp [sortNat]
  | cons x xs ih =>
    simp [sortNat]
    exact (ih.cons x).trans (insertNat_perm x (xs.foldr insertNat []))

theorem perm_of_sortNat_eq {xs ys : List ℕ} (h : sortNat xs = sortNat ys) :
    List.Perm xs ys := by
  have hx := sortNat_perm xs
  have hy := sortNat_perm ys
  rw [h] at hx
  exact hx.trans hy.symm

theorem image_perm_of_isAuto
    (design p : List ℕ) (h : isAuto design p = true) :
    List.Perm (design.map (imageMask p)) design := by
  unfold isAuto at h
  exact perm_of_sortNat_eq (beq_iff_eq.mp h)

theorem zip_map_left {α β γ : Type*} (f : α → γ) :
    ∀ (xs : List α) (ys : List β),
      (xs.map f).zip ys = (xs.zip ys).map fun p => (f p.1, p.2)
  | [], ys => by simp
  | x :: xs, ys => by
    cases ys with
    | nil => simp
    | cons y ys =>
      simp [zip_map_left f xs ys]

theorem mem_rangeNat {x lo hi : ℕ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    x ∈ rangeNat lo hi := by
  unfold rangeNat
  refine List.mem_map.mpr ⟨x - lo, ?_, ?_⟩
  · exact List.mem_range.mpr (by omega)
  · omega

theorem mem_padsFor_of_bounds
    (degs pad : List ℕ)
    (hlen : pad.length = degs.length)
    (hbounds : ∀ z ∈ degs.zip pad,
      (3 - z.1) ≤ z.2 ∧ z.1 + z.2 ≤ 5) :
    pad ∈ padsFor degs := by
  unfold padsFor
  apply mem_cartesian_of_zip
  · simpa using hlen
  · intro z hz
    rw [zip_map_left] at hz
    obtain ⟨z0, hz0, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hlo, hhi⟩ := hbounds z0 hz0
    exact mem_rangeNat hlo (by omega)

def maskToFinset (m : ℕ) : Finset (Fin 6) :=
  (Finset.univ : Finset (Fin 6)).filter fun i => bit m i.val = 1

def finsetToMask (q : Finset (Fin 6)) : ℕ :=
  (if (0 : Fin 6) ∈ q then 1 else 0) +
  (if (1 : Fin 6) ∈ q then 2 else 0) +
  (if (2 : Fin 6) ∈ q then 4 else 0) +
  (if (3 : Fin 6) ∈ q then 8 else 0) +
  (if (4 : Fin 6) ∈ q then 16 else 0) +
  (if (5 : Fin 6) ∈ q then 32 else 0)

theorem finsetToMask_bit (q : Finset (Fin 6)) (i : Fin 6) :
    bit (finsetToMask q) i.val = 1 ↔ i ∈ q := by
  decide +revert

theorem maskToFinset_finsetToMask (q : Finset (Fin 6)) :
    maskToFinset (finsetToMask q) = q := by
  ext i
  simp [maskToFinset, finsetToMask_bit]

theorem finsetToMask_maskToFinset (m : ℕ) (h : m < 64) :
    finsetToMask (maskToFinset m) = m := by
  interval_cases m <;> decide

#print axioms E19PaddingClassify.maskToFinset_finsetToMask
#print axioms E19PaddingClassify.finsetToMask_maskToFinset

def padOfIdx (x : ℕ) : List ℕ :=
  [x % 5, (x/5) % 5, (x/25) % 5, (x/125) % 5, (x/625) % 5, (x/3125) % 5]

def designOf : ℕ → List ℕ
  | 0 => [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48]
  | 1 => [3,5,6,9,10,12,17,18,20,33,34,36,56]
  | 2 => [3,5,6,9,10,17,18,33,34,60]
  | 3 => [3,5,6,9,10,17,20,24,33,44,50]
  | 4 => [3,5,6,9,18,28,36,42,49]
  | 5 => [3,5,9,14,18,20,24,34,36,40,49]
  | 6 => [3,5,9,17,33,62]
  | 7 => [3,5,9,18,20,24,46,49]
  | 8 => [3,12,21,26,38,41,48]
  | _ => [63]

def repsOf : ℕ → List (List ℕ)
  | 4 => [[0,0,0,0,0,0]]
  | 6 => [[0,1,1,1,1,1],[0,1,1,1,1,2]]
  | 7 => [[0,0,0,0,0,1],[0,0,0,0,0,2],[0,0,0,1,0,1]]
  | 8 => [[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,0,2],[0,0,0,0,1,1],
           [0,0,0,1,0,1],[0,0,0,1,1,1],[0,1,0,1,0,1],[0,1,0,1,1,0]]
  | 9 => [[2,2,2,2,2,2]]
  | _ => []

def designFinset (ty : ℕ) : Finset (Finset (Fin 6)) :=
  ((designOf ty).map maskToFinset).toFinset

def designList (ty : ℕ) : List (Finset (Fin 6)) :=
  (designOf ty).map maskToFinset

/-- Abstract pairwise balanced exact cover of the edges of `K6`. -/
def IsPBD6 (D : Finset (Finset (Fin 6))) : Prop :=
  (∀ q ∈ D, 2 ≤ q.card) ∧
  (∀ q ∈ D, ∀ r ∈ D, q ≠ r → (q ∩ r).card ≤ 1) ∧
  (∀ i j : Fin 6, i ≠ j → ∃! q : Finset (Fin 6),
    q ∈ D ∧ i ∈ q ∧ j ∈ q)

/-- List-level exact-cover validation of the tabulated representatives. -/
theorem designList_exact_cover_pair_unique (ty : ℕ) (hty : ty < 10) :
    ∀ i j : Fin 6, i ≠ j →
      ∃! q ∈ designList ty, i ∈ q ∧ j ∈ q := by
  interval_cases ty <;> decide

theorem designList_card_ge_two (ty : ℕ) (hty : ty < 10) :
    ∀ q ∈ designList ty, 2 ≤ q.card := by
  interval_cases ty <;> decide

/-- In an exact cover of index pairs, distinct blocks automatically overlap in at most
one index. -/
theorem pairwise_inter_of_exact_cover_list
    (D : List (Finset (Fin 6)))
    (hcover : ∀ i j : Fin 6, i ≠ j → ∃! q ∈ D,
      i ∈ q ∧ j ∈ q)
    {q r : Finset (Fin 6)}
    (hq : q ∈ D) (hr : r ∈ D) (hqr : q ≠ r) :
    (q ∩ r).card ≤ 1 := by
  by_contra hnot
  have hgt : 1 < (q ∩ r).card := Nat.lt_of_not_ge hnot
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨q0, hq0, huniq⟩ := hcover i j hij
  have hpq : q ∈ D ∧ i ∈ q ∧ j ∈ q :=
    ⟨hq, (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hj).1⟩
  have hpr : r ∈ D ∧ i ∈ r ∧ j ∈ r :=
    ⟨hr, (Finset.mem_inter.mp hi).2, (Finset.mem_inter.mp hj).2⟩
  have hqq0 : q = q0 := huniq q hpq
  have hrq0 : r = q0 := huniq r hpr
  exact hqr (hqq0.trans hrq0.symm)

theorem designList_pairwise_inter
    (ty : ℕ) (hty : ty < 10)
    {q r : Finset (Fin 6)}
    (hq : q ∈ designList ty) (hr : r ∈ designList ty) (hqr : q ≠ r) :
    (q ∩ r).card ≤ 1 :=
  pairwise_inter_of_exact_cover_list (designList ty)
    (designList_exact_cover_pair_unique ty hty) hq hr hqr

#print axioms E19PaddingClassify.designList_exact_cover_pair_unique
#print axioms E19PaddingClassify.designList_card_ge_two
#print axioms E19PaddingClassify.designList_pairwise_inter

/-- Every tabulated PBD representative is genuinely an exact cover of the fifteen pairs
of block indices.  This is a kernel-reduced finite proof, not a trust assumption on the table. -/
theorem designOf_exact_cover_pair_unique (ty : ℕ) (hty : ty < 10) :
    ∀ i j : Fin 6, i ≠ j →
      ∃! m ∈ designOf ty, i ∈ maskToFinset m ∧ j ∈ maskToFinset m := by
  interval_cases ty <;> decide

#print axioms E19PaddingClassify.designOf_exact_cover_pair_unique

-- Row layout: type, six padding entries, six permutation entries, six representative entries.
def witnessData : List (List ℕ) := [
  [4,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,0],
  [6,0,1,1,1,1,1,0,1,2,3,4,5,0,1,1,1,1,1],
  [6,0,1,1,1,1,2,0,1,2,3,4,5,0,1,1,1,1,2],
  [6,0,1,1,1,2,1,0,1,2,3,5,4,0,1,1,1,1,2],
  [6,0,1,1,2,1,1,0,1,2,5,3,4,0,1,1,1,1,2],
  [6,0,1,2,1,1,1,0,1,5,2,3,4,0,1,1,1,1,2],
  [6,0,2,1,1,1,1,0,5,1,2,3,4,0,1,1,1,1,2],
  [7,0,0,0,0,0,1,0,1,2,3,4,5,0,0,0,0,0,1],
  [7,0,0,0,0,0,2,0,1,2,3,4,5,0,0,0,0,0,2],
  [7,0,0,0,1,0,1,0,1,2,3,4,5,0,0,0,1,0,1],
  [7,0,0,1,0,0,1,0,1,3,2,4,5,0,0,0,1,0,1],
  [7,0,1,0,0,0,1,0,3,1,2,4,5,0,0,0,1,0,1],
  [8,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,0],
  [8,0,0,0,0,0,1,0,1,2,3,4,5,0,0,0,0,0,1],
  [8,0,0,0,0,0,2,0,1,2,3,4,5,0,0,0,0,0,2],
  [8,0,0,0,0,1,0,0,1,3,2,5,4,0,0,0,0,0,1],
  [8,0,0,0,0,1,1,0,1,2,3,4,5,0,0,0,0,1,1],
  [8,0,0,0,0,2,0,0,1,3,2,5,4,0,0,0,0,0,2],
  [8,0,0,0,1,0,0,0,1,4,5,2,3,0,0,0,0,0,1],
  [8,0,0,0,1,0,1,0,1,2,3,4,5,0,0,0,1,0,1],
  [8,0,0,0,1,1,0,1,0,2,3,5,4,0,0,0,1,0,1],
  [8,0,0,0,1,1,1,0,1,2,3,4,5,0,0,0,1,1,1],
  [8,0,0,0,2,0,0,0,1,4,5,2,3,0,0,0,0,0,2],
  [8,0,0,1,0,0,0,0,1,5,4,3,2,0,0,0,0,0,1],
  [8,0,0,1,0,0,1,1,0,3,2,4,5,0,0,0,1,0,1],
  [8,0,0,1,0,1,0,0,1,3,2,5,4,0,0,0,1,0,1],
  [8,0,0,1,0,1,1,0,1,3,2,5,4,0,0,0,1,1,1],
  [8,0,0,1,1,0,0,0,1,4,5,2,3,0,0,0,0,1,1],
  [8,0,0,1,1,0,1,0,1,4,5,2,3,0,0,0,1,1,1],
  [8,0,0,1,1,1,0,0,1,5,4,3,2,0,0,0,1,1,1],
  [8,0,0,2,0,0,0,0,1,5,4,3,2,0,0,0,0,0,2],
  [8,0,1,0,0,0,0,4,5,0,1,2,3,0,0,0,0,0,1],
  [8,0,1,0,0,0,1,2,3,0,1,4,5,0,0,0,1,0,1],
  [8,0,1,0,0,1,0,2,3,1,0,5,4,0,0,0,1,0,1],
  [8,0,1,0,0,1,1,2,3,0,1,4,5,0,0,0,1,1,1],
  [8,0,1,0,1,0,0,2,3,4,5,0,1,0,0,0,1,0,1],
  [8,0,1,0,1,0,1,0,1,2,3,4,5,0,1,0,1,0,1],
  [8,0,1,0,1,1,0,0,1,2,3,4,5,0,1,0,1,1,0],
  [8,0,1,1,0,0,0,2,3,5,4,1,0,0,0,0,1,0,1],
  [8,0,1,1,0,0,1,0,1,3,2,5,4,0,1,0,1,1,0],
  [8,0,1,1,0,1,0,0,1,3,2,5,4,0,1,0,1,0,1],
  [8,0,1,1,1,0,0,2,3,4,5,0,1,0,0,0,1,1,1],
  [8,0,2,0,0,0,0,4,5,0,1,2,3,0,0,0,0,0,2],
  [8,1,0,0,0,0,0,5,4,0,1,3,2,0,0,0,0,0,1],
  [8,1,0,0,0,0,1,3,2,1,0,4,5,0,0,0,1,0,1],
  [8,1,0,0,0,1,0,3,2,0,1,5,4,0,0,0,1,0,1],
  [8,1,0,0,0,1,1,3,2,0,1,5,4,0,0,0,1,1,1],
  [8,1,0,0,1,0,0,3,2,4,5,1,0,0,0,0,1,0,1],
  [8,1,0,0,1,0,1,1,0,2,3,5,4,0,1,0,1,1,0],
  [8,1,0,0,1,1,0,1,0,2,3,5,4,0,1,0,1,0,1],
  [8,1,0,1,0,0,0,3,2,5,4,0,1,0,0,0,1,0,1],
  [8,1,0,1,0,0,1,1,0,3,2,4,5,0,1,0,1,0,1],
  [8,1,0,1,0,1,0,1,0,3,2,4,5,0,1,0,1,1,0],
  [8,1,0,1,1,0,0,3,2,5,4,0,1,0,0,0,1,1,1],
  [8,1,1,0,0,0,0,4,5,0,1,2,3,0,0,0,0,1,1],
  [8,1,1,0,0,0,1,4,5,0,1,2,3,0,0,0,1,1,1],
  [8,1,1,0,0,1,0,5,4,0,1,3,2,0,0,0,1,1,1],
  [8,1,1,0,1,0,0,4,5,2,3,0,1,0,0,0,1,1,1],
  [8,1,1,1,0,0,0,5,4,3,2,0,1,0,0,0,1,1,1],
  [8,2,0,0,0,0,0,5,4,0,1,3,2,0,0,0,0,0,2],
  [9,2,2,2,2,2,2,0,1,2,3,4,5,2,2,2,2,2,2]]

def rowPart (xs : List ℕ) (o : ℕ) : List ℕ :=
  [xs.getD o 0,xs.getD (o+1) 0,xs.getD (o+2) 0,xs.getD (o+3) 0,xs.getD (o+4) 0,xs.getD (o+5) 0]

def checkWitnessRow (xs : List ℕ) : Bool :=
  let ty := xs.getD 0 0
  let pad := rowPart xs 1
  let perm := rowPart xs 7
  let rep := rowPart xs 13
  let design := designOf ty
  decide (ty < 10) &&
  (sortNat perm == [0,1,2,3,4,5]) &&
  isAuto design perm &&
  (actPad pad perm == rep) &&
  (repsOf ty).contains rep

def checkWitnessTable : Bool := witnessData.all checkWitnessRow

def hasWitness (ty : ℕ) (pad : List ℕ) : Bool :=
  witnessData.any fun xs => decide (xs.getD 0 0 = ty) && (rowPart xs 1 == pad)

def coverageType (ty : ℕ) : Bool :=
  let design := designOf ty
  let degs := (List.range 6).map (deg design)
  (padsFor degs).all fun pad =>
    cond (viable design degs pad) (hasWitness ty pad) true

def checkCoverage : Bool := (List.range 10).all coverageType

def paddingClassificationChecked : Bool := checkWitnessTable && checkCoverage

#eval paddingClassificationChecked

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem witnessTable_ok : checkWitnessTable = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem coverage_ok : checkCoverage = true := by
  decide +kernel

theorem paddingClassificationChecked_true : paddingClassificationChecked = true := by
  unfold paddingClassificationChecked
  rw [witnessTable_ok, coverage_ok]
  rfl

/-- Reflection interface for the finite padding checker.  If a padding vector is in the
bounded Cartesian enumeration and survives cost/support viability, the certificate provides an
explicit permutation taking it to one of the tabulated orbit representatives. -/
theorem exists_padding_witness
    (ty : ℕ) (pad : List ℕ)
    (hty : ty < 10)
    (hpadmem : pad ∈ padsFor ((List.range 6).map (deg (designOf ty))))
    (hviable : viable (designOf ty) ((List.range 6).map (deg (designOf ty))) pad = true) :
    ∃ perm rep : List ℕ,
      sortNat perm = [0,1,2,3,4,5] ∧
      isAuto (designOf ty) perm = true ∧
      actPad pad perm = rep ∧
      rep ∈ repsOf ty := by
  have htymem : ty ∈ List.range 10 := List.mem_range.mpr hty
  have hcovty : coverageType ty = true :=
    List.all_eq_true.mp coverage_ok ty htymem
  unfold coverageType at hcovty
  have hcond := List.all_eq_true.mp hcovty pad hpadmem
  rw [hviable] at hcond
  change hasWitness ty pad = true at hcond
  obtain ⟨xs, hxs, hpred⟩ := List.any_eq_true.mp hcond
  have hchecked := List.all_eq_true.mp witnessTable_ok xs hxs
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpred
  obtain ⟨hxtystart, hpadrow⟩ := hpred
  have htyeq : xs.getD 0 0 = ty := hxtystart
  unfold checkWitnessRow at hchecked
  rw [Bool.and_eq_true] at hchecked
  obtain ⟨hfirst4, hrepinB⟩ := hchecked
  rw [Bool.and_eq_true] at hfirst4
  obtain ⟨hfirst3, hactB⟩ := hfirst4
  rw [Bool.and_eq_true] at hfirst3
  obtain ⟨hfirst2, hauto⟩ := hfirst3
  rw [Bool.and_eq_true] at hfirst2
  obtain ⟨hty10B, hpermSortB⟩ := hfirst2
  have hpermSort : sortNat (rowPart xs 7) = [0,1,2,3,4,5] := beq_iff_eq.mp hpermSortB
  have hact : actPad (rowPart xs 1) (rowPart xs 7) = rowPart xs 13 := beq_iff_eq.mp hactB
  refine ⟨rowPart xs 7, rowPart xs 13, hpermSort, ?_, ?_, ?_⟩
  · rw [← htyeq]
    exact hauto
  · rw [← hpadrow]
    exact hact
  · rw [← htyeq]
    exact List.contains_iff_mem.mp hrepinB

/-- Fully reflected finite padding classification.  The bounds are the raw block-size bounds
`max(0,3-d_i)≤p_i` and `d_i+p_i≤5`; the conclusion gives the explicit automorphism orbit representative. -/
theorem exists_padding_witness_of_bounds
    (ty : ℕ) (pad : List ℕ)
    (hty : ty < 10)
    (hlen : pad.length = 6)
    (hbounds : ∀ z ∈ ((List.range 6).map (deg (designOf ty))).zip pad,
      (3 - z.1) ≤ z.2 ∧ z.1 + z.2 ≤ 5)
    (hviable : viable (designOf ty) ((List.range 6).map (deg (designOf ty))) pad = true) :
    ∃ perm rep : List ℕ,
      sortNat perm = [0,1,2,3,4,5] ∧
      isAuto (designOf ty) perm = true ∧
      actPad pad perm = rep ∧
      rep ∈ repsOf ty := by
  apply exists_padding_witness ty pad hty _ hviable
  apply mem_padsFor_of_bounds
  · simpa using hlen
  · exact hbounds

/-- Semantic form of padding classification: the witness row permutation is a genuine
permutation of the six block coordinates, not merely a sorted-list equality. -/
theorem exists_padding_witness_semantic
    (ty : ℕ) (pad : List ℕ)
    (hty : ty < 10)
    (hlen : pad.length = 6)
    (hbounds : ∀ z ∈ ((List.range 6).map (deg (designOf ty))).zip pad,
      (3 - z.1) ≤ z.2 ∧ z.1 + z.2 ≤ 5)
    (hviable : viable (designOf ty) ((List.range 6).map (deg (designOf ty))) pad = true) :
    ∃ perm rep : List ℕ,
      List.Perm perm [0,1,2,3,4,5] ∧
      List.Perm ((designOf ty).map (imageMask perm)) (designOf ty) ∧
      actPad pad perm = rep ∧
      rep ∈ repsOf ty := by
  obtain ⟨perm, rep, hsort, hauto, hact, hrep⟩ :=
    exists_padding_witness_of_bounds ty pad hty hlen hbounds hviable
  have hp : List.Perm perm [0,1,2,3,4,5] := by
    have hs := sortNat_perm perm
    rwa [hsort] at hs
  exact ⟨perm, rep, hp, image_perm_of_isAuto (designOf ty) perm hauto, hact, hrep⟩

#print axioms E19PaddingClassify.paddingClassificationChecked_true
#print axioms E19PaddingClassify.exists_padding_witness
#print axioms E19PaddingClassify.exists_padding_witness_of_bounds
#print axioms E19PaddingClassify.exists_padding_witness_semantic

#print axioms E19PaddingClassify.choose2m1_eq_choose_two_sub_one

end E19PaddingClassify
