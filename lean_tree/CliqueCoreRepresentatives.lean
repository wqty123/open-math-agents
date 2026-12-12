import Mathlib

/-!
Standalone exact alignment between the fifteen anchored high-clique cores and the padding
representatives.  The original table rows use canonical-order arrangements: canonical coordinate
`j` is the input block `perm[j]`.  This file converts each row to the corresponding forward
input→canonical permutation `coreForwardPerm`; both incidence relabeling and `actPad` below use
that forward convention.
-/

namespace E19CliqueCoreRepresentatives

open Finset
open scoped Classical

def bit (m i : ℕ) : ℕ := (m >>> i) &&& 1

def maskToFinset13 (m : ℕ) : Finset (Fin 13) :=
  (Finset.univ : Finset (Fin 13)).filter fun x => bit m x.val = 1

def maskToFinset6 (m : ℕ) : Finset (Fin 6) :=
  (Finset.univ : Finset (Fin 6)).filter fun x => bit m x.val = 1

def finsetMask6 (q : Finset (Fin 6)) : ℕ :=
  q.sum fun i => 1 <<< i.val

def incSet (A : Fin 6 → Finset (Fin 13)) (z : Fin 13) : Finset (Fin 6) :=
  (Finset.univ : Finset (Fin 6)).filter fun i => z ∈ A i

def incTypes (A : Fin 6 → Finset (Fin 13)) : Finset (Finset (Fin 6)) :=
  ((Finset.univ : Finset (Fin 13)).image fun z => incSet A z).filter fun q => 2 ≤ q.card

def privateVertices (A : Fin 6 → Finset (Fin 13)) (i : Fin 6) : Finset (Fin 13) :=
  (A i).filter fun z => ¬ 2 ≤ (incSet A z).card

def privateCountList (A : Fin 6 → Finset (Fin 13)) : List ℕ :=
  [(privateVertices A 0).card, (privateVertices A 1).card, (privateVertices A 2).card,
   (privateVertices A 3).card, (privateVertices A 4).card, (privateVertices A 5).card]

/-- Position of label `x` in a canonical-order arrangement `perm`: canonical coordinate `j`
represents input coordinate `perm[j]`. -/
def posIn (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => if x = y then 0 else 1 + posIn x ys

def posList (perm : List ℕ) (x : ℕ) : ℕ := posIn x perm

def imageMaskPos (perm : List ℕ) (m : ℕ) : ℕ :=
  (bit m 0 <<< posList perm 0) ||| (bit m 1 <<< posList perm 1) |||
  (bit m 2 <<< posList perm 2) ||| (bit m 3 <<< posList perm 3) |||
  (bit m 4 <<< posList perm 4) ||| (bit m 5 <<< posList perm 5)

def permuteTypesPos (perm : List ℕ) (A : Fin 6 → Finset (Fin 13)) : Finset (Finset (Fin 6)) :=
  (incTypes A).image fun q => maskToFinset6 (imageMaskPos perm (finsetMask6 q))

/-- Forward action of a coordinate permutation on padding values.  If `perm` maps old
block label `i` to new label `perm[i]`, the new padding at `perm[i]` is the old padding at `i`. -/
def actPad (pad perm : List ℕ) : List ℕ :=
  [pad.getD (posIn 0 perm) 0, pad.getD (posIn 1 perm) 0, pad.getD (posIn 2 perm) 0,
   pad.getD (posIn 3 perm) 0, pad.getD (posIn 4 perm) 0, pad.getD (posIn 5 perm) 0]

def designOf : ℕ → List ℕ
  | 4 => [3,5,6,9,18,28,36,42,49]
  | 6 => [3,5,9,17,33,62]
  | 7 => [3,5,9,18,20,24,46,49]
  | 8 => [3,12,21,26,38,41,48]
  | 9 => [63]
  | _ => []

def designFinset (ty : ℕ) : Finset (Finset (Fin 6)) :=
  ((designOf ty).map maskToFinset6).toFinset

def canonical6 : List ℕ := [0,1,2,3,4,5]

theorem lt6_of_mem_canonical6 {x : ℕ} (hx : x ∈ canonical6) : x < 6 := by
  simp [canonical6] at hx
  omega

def finOfLt6 (x : ℕ) (hx : x < 6) : Fin 6 := ⟨x, hx⟩

theorem memCanonical6Lt6 : ∀ x ∈ canonical6, x < 6 := by
  intro x hx
  exact lt6_of_mem_canonical6 hx

theorem memLt6_of_perm (perm : List ℕ) (h : List.Perm perm canonical6) :
    ∀ x ∈ perm, x < 6 := by
  intro x hx
  exact lt6_of_mem_canonical6 ((h.mem_iff).mp hx)

/-- Convert a list permutation of `canonical6` into the corresponding list of `Fin 6` entries. -/
abbrev finPermList (perm : List ℕ) (h : List.Perm perm canonical6) : List (Fin 6) :=
  perm.pmap finOfLt6 (memLt6_of_perm perm h)

theorem finPermList_canonical6 :
    finPermList canonical6 (List.Perm.refl canonical6) = List.finRange 6 := by
  decide

theorem finPermList_perm_finRange (perm : List ℕ) (h : List.Perm perm canonical6) :
    List.Perm (finPermList perm h) (List.finRange 6) := by
  have hp : List.Perm
      (perm.pmap finOfLt6 (memLt6_of_perm perm h))
      (canonical6.pmap finOfLt6 memCanonical6Lt6) :=
    List.Perm.pmap finOfLt6 h
  have hc : canonical6.pmap finOfLt6 memCanonical6Lt6 = List.finRange 6 := by
    decide
  simpa [finPermList, hc] using hp

theorem finPermList_nodup (perm : List ℕ) (h : List.Perm perm canonical6) :
    (finPermList perm h).Nodup := by
  exact (List.Perm.nodup_iff (finPermList_perm_finRange perm h)).mpr (List.nodup_finRange 6)

theorem finPermList_forall_mem (perm : List ℕ) (h : List.Perm perm canonical6) :
    ∀ x : Fin 6, x ∈ finPermList perm h := by
  intro x
  rw [List.Perm.mem_iff (finPermList_perm_finRange perm h)]
  exact List.mem_finRange x

theorem finPermList_length (perm : List ℕ) (h : List.Perm perm canonical6) :
    (finPermList perm h).length = 6 := by
  have hl := List.Perm.length_eq (finPermList_perm_finRange perm h)
  simpa using hl

/-- The genuine `Fin 6` equivalence encoded by a natural-list permutation.  Entry `i` of the
input list is the image of `i`; see the application lemma below. -/
def equivOfNatPerm (perm : List ℕ) (h : List.Perm perm canonical6) : Fin 6 ≃ Fin 6 :=
  (finCongr (finPermList_length perm h)).symm.trans
    (List.Nodup.getEquivOfForallMemList _ (finPermList_nodup perm h)
      (finPermList_forall_mem perm h))

/-- Raw equivalence indexed by the converted list itself.  Its length is6 by
`finPermList_length`; keeping this type avoids dependent casts in the alignment lemma. -/
def equivOfNatPermRaw (perm : List ℕ) (h : List.Perm perm canonical6) :
    Fin (finPermList perm h).length ≃ Fin 6 :=
  List.Nodup.getEquivOfForallMemList _ (finPermList_nodup perm h)
    (finPermList_forall_mem perm h)

/-- Semantic alignment: the `i`th entry of the natural permutation is the image of the
corresponding raw index. -/
theorem equivOfNatPermRaw_apply_val (perm : List ℕ) (h : List.Perm perm canonical6)
    (i : Fin (finPermList perm h).length) :
    ((equivOfNatPermRaw perm h i) : ℕ) = perm.getD i.1 0 := by
  have hi : i.1 < perm.length := by
    have hi0 := i.2
    simpa [finPermList] using hi0
  unfold equivOfNatPermRaw
  rw [List.Nodup.getEquivOfForallMemList_apply]
  unfold finPermList
  rw [List.get_eq_getElem]
  rw [List.getElem_pmap]
  rw [List.getD_eq_getElem perm 0 hi]
  rfl




/-- Incident degree of coordinate `i` in a mask-list design. -/
def deg (design : List ℕ) (i : ℕ) : ℕ :=
  (design.map fun m => bit m i).sum

def choose2m1 (size : ℕ) : ℕ := size * (size - 1) / 2 - 1

def paddingCost (degs pad : List ℕ) : ℕ :=
  ((degs.zip pad).map fun dp => choose2m1 (dp.1 + dp.2)).sum

/-- Forward input→canonical permutation lists.  These are inverse-position permutations of
the canonical-order arrangements in `corePerm`. -/
def coreForwardPerm : ℕ → List ℕ
  | 0 => [0,2,3,1,4,5]
  | 1 => [0,1,2,3,4,5]
  | 2 => [2,4,0,1,5,3]
  | 3 => [5,4,3,0,1,2]
  | 4 => [5,1,2,3,0,4]
  | 5 => [0,2,5,4,3,1]
  | 6 => [0,2,4,5,3,1]
  | 7 => [2,0,1,3,4,5]
  | 8 => [0,2,3,1,4,5]
  | 9 => [0,2,3,1,4,5]
  | 10 => [1,2,3,4,5,0]
  | 11 => [1,2,3,5,0,4]
  | 12 => [1,5,2,0,4,3]
  | 13 => [0,1,2,3,4,5]
  | 14 => [1,2,3,4,5,0]
  | _ => [0,1,2,3,4,5]

theorem coreForwardPerm_is_perm (ci : Fin 15) : List.Perm (coreForwardPerm ci.1) canonical6 := by
  fin_cases ci <;> decide

def coreInputToCanonicalEquiv (ci : Fin 15) : Fin 6 ≃ Fin 6 :=
  equivOfNatPerm (coreForwardPerm ci.1) (coreForwardPerm_is_perm ci)

def img (e : Fin 6 ≃ Fin 6) (W : Finset (Finset (Fin 6))) : Finset (Finset (Fin 6)) :=
  W.image (Finset.map e.toEmbedding)

def coreMask : ℕ → ℕ → ℕ
  | 0, i => match i with
    | 0 => 7
    | 1 => 25
    | 2 => 42
    | 3 => 52
    | 4 => 97
    | 5 => 82
    | _ => 0
  | 1, i => match i with
    | 0 => 7
    | 1 => 25
    | 2 => 42
    | 3 => 52
    | 4 => 1554
    | 5 => 2572
    | _ => 0
  | 2, i => match i with
    | 0 => 7
    | 1 => 25
    | 2 => 97
    | 3 => 42
    | 4 => 210
    | 5 => 332
    | _ => 0
  | 3, i => match i with
    | 0 => 7
    | 1 => 25
    | 2 => 266
    | 3 => 1793
    | 4 => 2578
    | 5 => 3084
    | _ => 0
  | 4, i => match i with
    | 0 => 7
    | 1 => 25
    | 2 => 97
    | 3 => 385
    | 4 => 170
    | 5 => 338
    | _ => 0
  | 5, i => match i with
    | 0 => 7
    | 1 => 25
    | 2 => 266
    | 3 => 1793
    | 4 => 2578
    | 5 => 4620
    | _ => 0
  | 6, i => match i with
    | 0 => 7
    | 1 => 25
    | 2 => 97
    | 3 => 1066
    | 4 => 2130
    | 5 => 4172
    | _ => 0
  | 7, i => match i with
    | 0 => 7
    | 1 => 25
    | 2 => 266
    | 3 => 788
    | 4 => 1313
    | 5 => 2098
    | _ => 0
  | 8, i => match i with
    | 0 => 7
    | 1 => 25
    | 2 => 42
    | 3 => 52
    | 4 => 545
    | 5 => 3602
    | _ => 0
  | 9, i => match i with
    | 0 => 7
    | 1 => 25
    | 2 => 42
    | 3 => 52
    | 4 => 97
    | 5 => 210
    | _ => 0
  | 10, i => match i with
    | 0 => 7
    | 1 => 25
    | 2 => 97
    | 3 => 385
    | 4 => 3585
    | 5 => 682
    | _ => 0
  | 11, i => match i with
    | 0 => 7
    | 1 => 25
    | 2 => 97
    | 3 => 3201
    | 4 => 170
    | 5 => 212
    | _ => 0
  | 12, i => match i with
    | 0 => 7
    | 1 => 25
    | 2 => 97
    | 3 => 554
    | 4 => 1100
    | 5 => 3585
    | _ => 0
  | 13, i => match i with
    | 0 => 7
    | 1 => 25
    | 2 => 97
    | 3 => 385
    | 4 => 1537
    | 5 => 6145
    | _ => 0
  | 14, i => match i with
    | 0 => 7
    | 1 => 25
    | 2 => 97
    | 3 => 385
    | 4 => 1537
    | 5 => 682
    | _ => 0
  | _, _ => 0

def coreBlocks (ci : Fin 15) (i : Fin 6) : Finset (Fin 13) :=
  maskToFinset13 (coreMask ci.1 i.1)

def coreTy : ℕ → ℕ
  | 0 => 8
  | 1 => 8
  | 2 => 8
  | 3 => 4
  | 4 => 7
  | 5 => 8
  | 6 => 8
  | 7 => 8
  | 8 => 8
  | 9 => 8
  | 10 => 6
  | 11 => 7
  | 12 => 7
  | 13 => 9
  | 14 => 6
  | _ => 0

def corePerm : ℕ → List ℕ
  | 0 => [0,3,1,2,4,5]
  | 1 => [0,1,2,3,4,5]
  | 2 => [2,3,0,5,1,4]
  | 3 => [3,4,5,2,1,0]
  | 4 => [4,1,2,3,5,0]
  | 5 => [0,5,1,4,3,2]
  | 6 => [0,5,1,4,2,3]
  | 7 => [1,2,0,3,4,5]
  | 8 => [0,3,1,2,4,5]
  | 9 => [0,3,1,2,4,5]
  | 10 => [5,0,1,2,3,4]
  | 11 => [4,0,1,2,5,3]
  | 12 => [3,0,2,5,4,1]
  | 13 => [0,1,2,3,4,5]
  | 14 => [5,0,1,2,3,4]
  | _ => [0,0,0,0,0,0]

def coreRepPad : ℕ → List ℕ
  | 0 => [0,0,0,0,0,0]
  | 1 => [0,0,0,0,1,1]
  | 2 => [0,0,0,1,0,1]
  | 3 => [0,0,0,0,0,0]
  | 4 => [0,0,0,0,0,1]
  | 5 => [0,1,0,1,1,0]
  | 6 => [0,1,0,1,0,1]
  | 7 => [0,0,0,1,1,1]
  | 8 => [0,0,0,0,0,2]
  | 9 => [0,0,0,0,0,1]
  | 10 => [0,1,1,1,1,2]
  | 11 => [0,0,0,0,0,2]
  | 12 => [0,0,0,1,0,1]
  | 13 => [2,2,2,2,2,2]
  | 14 => [0,1,1,1,1,1]
  | _ => [0,0,0,0,0,0]


def support6 (A : Fin 6 → Finset (Fin 13)) : Finset (Fin 13) :=
  (Finset.univ : Finset (Fin 6)).biUnion A

/-- Correct large-block cost contribution `choose(size,2)-1`. -/
def blockCost (size : ℕ) : ℕ := size * (size - 1) / 2 - 1

def coreCost (ci : Fin 15) : ℕ :=
  ∑ i : Fin 6, blockCost (coreBlocks ci i).card

def coreRepIndex : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | 3 => 0
  | 4 => 0
  | 5 => 7
  | 6 => 6
  | 7 => 5
  | 8 => 2
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 2
  | 13 => 0
  | 14 => 0
  | _ => 0

theorem corePerm_entry_lt6 (ci : Fin 15) (j : Fin 6) :
    (corePerm ci.1).getD j.1 0 < 6 := by
  fin_cases ci <;> fin_cases j <;> decide

/-- Canonical-order block system: canonical block `j` is original block `corePerm[j]`.
This is the exact semantics of `core_rep_alignment_direct.md`. -/
def coreCanonicalBlocks (ci : Fin 15) (j : Fin 6) : Finset (Fin 13) :=
  coreBlocks ci ⟨(corePerm ci.1).getD j.1 0, corePerm_entry_lt6 ci j⟩

/-- Direct reordered incidence-type alignment, with no automorphism permutation involved. -/
theorem core_reordered_incTypes_match (ci : Fin 15) :
    incTypes (coreCanonicalBlocks ci) = designFinset (coreTy ci.1) := by
  fin_cases ci <;> decide

/-- Direct reordered private-padding alignment, with no automorphism permutation involved. -/
theorem core_reordered_private_padding_match (ci : Fin 15) :
    privateCountList (coreCanonicalBlocks ci) = coreRepPad ci.1 := by
  fin_cases ci <;> decide

/-- Raw geometric validation of each concrete core. -/
theorem core_blocks_linear (ci : Fin 15) :
    ∀ i j : Fin 6, i ≠ j → ((coreBlocks ci i) ∩ (coreBlocks ci j)).card ≤ 1 := by
  fin_cases ci <;> decide

theorem core_blocks_pairwise_intersecting (ci : Fin 15) :
    ∀ i j : Fin 6, i ≠ j → ((coreBlocks ci i) ∩ (coreBlocks ci j)).Nonempty := by
  fin_cases ci <;> decide

theorem core_blocks_size (ci : Fin 15) :
    ∀ i : Fin 6, 3 ≤ (coreBlocks ci i).card ∧ (coreBlocks ci i).card ≤ 5 := by
  fin_cases ci <;> decide

/-- Bit-level canonical-order-arrangement form of the incidence alignment, retained as a
cross-check.  The downstream census interface is `core_incTypes_match_img` below. -/
theorem core_incTypes_match (ci : Fin 15) :
    permuteTypesPos (corePerm ci.1) (coreBlocks ci) = designFinset (coreTy ci.1) := by
  fin_cases ci <;> decide

/-- Standard census-interface form of the same incidence-type alignment: a genuine `Fin 6`
equivalence transports input incidence types exactly onto the canonical representative design. -/
theorem core_incTypes_match_img (ci : Fin 15) :
    img (coreInputToCanonicalEquiv ci) (incTypes (coreBlocks ci)) = designFinset (coreTy ci.1) := by
  fin_cases ci <;> decide

/-- Exact private-padding alignment for all fifteen cores. -/
theorem core_private_padding_match (ci : Fin 15) :
    actPad (privateCountList (coreBlocks ci)) (coreForwardPerm ci.1) = coreRepPad ci.1 := by
  fin_cases ci <;> decide

/-- Direct size accounting in the canonical padding form: each reordered core block size is
exactly the representative design degree plus representative private padding. -/
theorem core_canonical_block_card_eq_deg_add_rep (ci : Fin 15) (j : Fin 6) :
    (coreCanonicalBlocks ci j).card =
      deg (designOf (coreTy ci.1)) j.1 + (coreRepPad ci.1).getD j.1 0 := by
  fin_cases ci <;> fin_cases j <;> decide

/-- Direct support accounting in the canonical padding form. -/
theorem core_canonical_support_card_eq_design_length_add_sum_rep (ci : Fin 15) :
    (support6 (coreCanonicalBlocks ci)).card =
      (designOf (coreTy ci.1)).length + (coreRepPad ci.1).sum := by
  fin_cases ci <;> decide

/-- Direct cost accounting: geometric block-cost sum equals the padding classifier's
`choose2m1(deg+pad)` cost for the corresponding representative row. -/
theorem core_canonical_cost_eq_padding_cost (ci : Fin 15) :
    (∑ j : Fin 6, choose2m1 (coreCanonicalBlocks ci j).card) =
      paddingCost ((List.range 6).map (deg (designOf (coreTy ci.1)))) (coreRepPad ci.1) := by
  fin_cases ci <;> decide

/-- Finite viability data for each representative core: support is within the 13-vertex core,
the large-block cost obeys the `≤23` budget, and the divisible-pair lower-bound slack test holds. -/
theorem core_cost_support_viable (ci : Fin 15) :
    coreCost ci ≤ 23 ∧
    (support6 (coreBlocks ci)).card ≤ 13 ∧
    12 ≤ (support6 (coreBlocks ci)).card + 3 * ((23 - coreCost ci) / 2) := by
  fin_cases ci <;> decide

/-- The representative padding row is exactly the tabulated row of `repsOf` at the supplied
representative index.  The small `repsOf` table is included here so the alignment is standalone. -/
def repsOf : ℕ → List (List ℕ)
  | 4 => [[0,0,0,0,0,0]]
  | 6 => [[0,1,1,1,1,1],[0,1,1,1,1,2]]
  | 7 => [[0,0,0,0,0,1],[0,0,0,0,0,2],[0,0,0,1,0,1]]
  | 8 => [[0,0,0,0,0,0],[0,0,0,0,0,1],[0,0,0,0,0,2],[0,0,0,0,1,1],
           [0,0,0,1,0,1],[0,0,0,1,1,1],[0,1,0,1,0,1],[0,1,0,1,1,0]]
  | 9 => [[2,2,2,2,2,2]]
  | _ => []

theorem core_reppad_eq_indexed_rep (ci : Fin 15) :
    (repsOf (coreTy ci.1)).getD (coreRepIndex ci.1) [] = coreRepPad ci.1 := by
  fin_cases ci <;> decide

theorem core_reppad_mem_repsOf (ci : Fin 15) :
    coreRepPad ci.1 ∈ repsOf (coreTy ci.1) := by
  fin_cases ci <;> decide


/-- Forward coordinate relabeling of a six-bit mask, in the same convention as
`PaddingClassificationForward.imageMask`: entry `perm[i]` is the new coordinate of old
block label `i`. -/
def imageMaskFwd (perm : List ℕ) (m : ℕ) : ℕ :=
  (bit m 0 <<< perm.getD 0 0) ||| (bit m 1 <<< perm.getD 1 0) |||
  (bit m 2 <<< perm.getD 2 0) ||| (bit m 3 <<< perm.getD 3 0) |||
  (bit m 4 <<< perm.getD 4 0) ||| (bit m 5 <<< perm.getD 5 0)

/-- Canonical representative form of the geometric padding-orbit target.  Here the orbit
permutation is a design automorphism inside the canonical frame; it is not the earlier
input→canonical census permutation.  For the concrete canonical representatives the identity
automorphism already sends private padding exactly to the tabulated representative row. -/
theorem core_canonical_padding_witness_target (ci : Fin 15) :
    ∃ perm rep : List ℕ,
      List.Perm perm canonical6 ∧
      List.Perm ((designOf (coreTy ci.1)).map (imageMaskFwd perm)) (designOf (coreTy ci.1)) ∧
      actPad (privateCountList (coreCanonicalBlocks ci)) perm = rep ∧
      rep ∈ repsOf (coreTy ci.1) := by
  refine ⟨canonical6, coreRepPad ci.1, ?_, ?_, ?_, ?_⟩
  all_goals fin_cases ci <;> decide

def CoreMatchesPaddingRep (ci : Fin 15) : Prop :=
  (∀ i j : Fin 6, i ≠ j → ((coreBlocks ci i) ∩ (coreBlocks ci j)).card ≤ 1) ∧
  (∀ i j : Fin 6, i ≠ j → ((coreBlocks ci i) ∩ (coreBlocks ci j)).Nonempty) ∧
  (∀ i : Fin 6, 3 ≤ (coreBlocks ci i).card ∧ (coreBlocks ci i).card ≤ 5) ∧
  img (coreInputToCanonicalEquiv ci) (incTypes (coreBlocks ci)) = designFinset (coreTy ci.1) ∧
  actPad (privateCountList (coreBlocks ci)) (coreForwardPerm ci.1) = coreRepPad ci.1 ∧
  incTypes (coreCanonicalBlocks ci) = designFinset (coreTy ci.1) ∧
  privateCountList (coreCanonicalBlocks ci) = coreRepPad ci.1 ∧
  (∀ j : Fin 6, (coreCanonicalBlocks ci j).card =
    deg (designOf (coreTy ci.1)) j.1 + (coreRepPad ci.1).getD j.1 0) ∧
  (support6 (coreCanonicalBlocks ci)).card =
    (designOf (coreTy ci.1)).length + (coreRepPad ci.1).sum ∧
  (∑ j : Fin 6, choose2m1 (coreCanonicalBlocks ci j).card) =
    paddingCost ((List.range 6).map (deg (designOf (coreTy ci.1)))) (coreRepPad ci.1) ∧
  (repsOf (coreTy ci.1)).getD (coreRepIndex ci.1) [] = coreRepPad ci.1 ∧
  coreRepPad ci.1 ∈ repsOf (coreTy ci.1)

/-- Unified interface: every anchored core is a validated linear pairwise-intersecting six-block
core whose incidence type and private padding exactly match its padding representative. -/
theorem core_matches_padding_rep (ci : Fin 15) : CoreMatchesPaddingRep ci := by
  fin_cases ci <;> refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

end E19CliqueCoreRepresentatives
