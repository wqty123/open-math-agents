import E19m.Bridge
import E19m.PBD6Data

/-!
Kernel-checkable PBD(6) exact-cover saturation certificate.

The certificate data is intentionally untrusted: every canonical node is rechecked as a
linear partial packing, and every witness edge is rechecked as exact equality between a
relabelled child state and the target canonical node.  The scan order is the natural
mask order `0,...,63`; only masks of cardinality at least two can be legal.
-/

open Finset E19Atomic E19AtomicMask E19PBD6Data

namespace E19PBD6Sat

def masksOK (bs : List ℕ) : Bool :=
  (bs.all (fun b => decide (b < 64)) && decide bs.Nodup) &&
    (bs.all (fun b => decide (2 ≤ count b)) &&
      bs.all (fun u => bs.all (fun v => u == v || clear (u &&& v) == 0)))

def legalMask (bs : List ℕ) (b : ℕ) : Bool :=
  decide (b < 64) && decide (2 ≤ count b) && decide (b ∉ bs) &&
    bs.all (fun u => clear (b &&& u) == 0)

def setBits : List ℕ → ℕ
  | [] => 0
  | b :: bs => setBits bs ||| (1 <<< b)

def setEqB (xs ys : List ℕ) : Bool := setBits xs == setBits ys

theorem testBit_setBits : ∀ (xs : List ℕ) (x : ℕ), (setBits xs).testBit x = decide (x ∈ xs)
  | [], x => by simp [setBits]
  | b :: bs, x => by
    rw [setBits, Nat.testBit_or, testBit_setBits bs x, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases h : x = b
    · simp [h]
    · have h' : b ≠ x := fun e => h e.symm
      simp [h, h']

theorem setEqB_toFinset {xs ys : List ℕ} (h : setEqB xs ys = true) : xs.toFinset = ys.toFinset := by
  simp only [setEqB, beq_iff_eq] at h
  ext x; simp only [List.mem_toFinset]
  have := congrArg (fun n => n.testBit x) h
  simp only [testBit_setBits, decide_eq_decide] at this
  exact this

/-- Witness `(target,wg)`: the child state `insert b bs`, relabelled by the
permutation-table entry `wg`, is exactly canonical node `target`. -/
def attemptOK (nodes : List (List ℕ)) (perms : List ℕ) (bs : List ℕ) (b : ℕ)
    (wt : ℕ × ℕ) : Bool :=
  decide (wt.1 < nodes.length) && decide (wt.2 < perms.length) &&
    setEqB ((b :: bs).map (applyMaskPos 6 (perms.getD wt.2 0))) (nodes.getD wt.1 [])

def checkScan (nodes : List (List ℕ)) (perms : List ℕ) (bs : List ℕ) :
    List ℕ → List (ℕ × ℕ) → Bool
  | [], [] => true
  | [], _ => false
  | m :: ms, ws =>
    if legalMask bs m then
      match ws with
      | w :: ws' => attemptOK nodes perms bs m w && checkScan nodes perms bs ms ws'
      | [] => false
    else checkScan nodes perms bs ms ws

def rowOK (nodes : List (List ℕ)) (edges : List (List (ℕ × ℕ))) (perms : List ℕ) (i : ℕ) : Bool :=
  let bs := nodes.getD i []
  masksOK bs && checkScan nodes perms bs (List.range 64) (edges.getD i [])

def satOK (nodes : List (List ℕ)) (edges : List (List (ℕ × ℕ))) (perms : List ℕ) : Bool :=
  decide (nodes.length = edges.length) &&
    (List.range nodes.length).all (rowOK nodes edges perms)

/-! ### Semantic objects -/

abbrev Fam := Finset (Finset (Fin 6))

def stateOf (bs : List ℕ) : Fam := bs.toFinset.image (decode 6)

abbrev img (e : Fin 6 ≃ Fin 6) (W : Fam) : Fam := W.image (Finset.map e.toEmbedding)

/-- Legal addition to a partial PBD: size at least two, absent, and pair-disjoint
from every existing dual block (linearity of the primal incidence family). -/
def DLegal (W : Fam) (B : Finset (Fin 6)) : Prop :=
  2 ≤ B.card ∧ B ∉ W ∧ (∀ U ∈ W, (B ∩ U).card ≤ 1)

theorem legalMask_of_legal {bs : List ℕ} (hw : masksOK bs = true) {B : Finset (Fin 6)}
    (hsize : 2 ≤ B.card) (hnotstate : B ∉ bs.toFinset.image (decode 6))
    (hlin : ∀ U ∈ bs.toFinset.image (decode 6), (B ∩ U).card ≤ 1) :
    legalMask bs (encode B) = true := by
  have hb : ∀ u ∈ bs, u < 64 := by
    have := hw
    simp only [masksOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact this.1.1
  simp only [legalMask, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨encode_lt B, ?_⟩, ?_⟩, ?_⟩
  · rw [count_encode]; exact hsize
  · intro hmem
    apply hnotstate
    have : decode 6 (encode B) ∈ bs.toFinset.image (decode 6) :=
      mem_image_of_mem _ (List.mem_toFinset.mpr hmem)
    rwa [decode_encode] at this
  · intro u hu
    have hu' : u < 2 ^ 6 := hb u hu
    have hmem : decode 6 u ∈ bs.toFinset.image (decode 6) :=
      mem_image_of_mem _ (List.mem_toFinset.mpr hu)
    have hcap := hlin _ hmem
    have : clear (encode B &&& u) == 0 := by
      rw [clear_zero_test, ← encode_decode hu', ← encode_inter, count_encode, decide_eq_true_eq]
      exact hcap
    exact this

theorem checkScan_sound {nodes : List (List ℕ)} {perms : List ℕ} {bs : List ℕ} :
    ∀ (cs : List ℕ) (ws : List (ℕ × ℕ)),
      checkScan nodes perms bs cs ws = true →
      ∀ b ∈ cs, legalMask bs b = true →
        ∃ w, attemptOK nodes perms bs b w = true := by
  intro cs
  induction cs with
  | nil => intro _ _ b hb; simp at hb
  | cons c cs ih =>
    intro ws h b hb hl
    unfold checkScan at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [if_pos hl] at h
      cases ws with
      | nil => exact absurd h (by simp)
      | cons w ws' =>
        simp only [Bool.and_eq_true] at h
        exact ⟨w, h.1⟩
    · by_cases hc : legalMask bs c = true
      · rw [if_pos hc] at h
        cases ws with
        | nil => exact absurd h (by simp)
        | cons w ws' =>
          simp only [Bool.and_eq_true] at h
          exact ih ws' h.2 b hb' hl
      · rw [if_neg hc] at h
        exact ih ws h b hb' hl

theorem legal_img {e : Fin 6 ≃ Fin 6} {W : Fam} {B : Finset (Fin 6)}
    (h : DLegal W B) : DLegal (img e W) (B.map e.toEmbedding) := by
  obtain ⟨h2, hnot, hlin⟩ := h
  refine ⟨by rw [card_map]; exact h2, ?_, ?_⟩
  · intro hm
    obtain ⟨U, hU, hmap⟩ := mem_image.mp hm
    exact hnot ((Finset.map_injective _).eq_iff.mp hmap ▸ hU)
  · intro U hU
    obtain ⟨U0, hU0, rfl⟩ := mem_image.mp hU
    rw [← map_inter, card_map]
    exact hlin U0 hU0

/-- Checker soundness: every legal one-block extension of a represented state has a
canonical target and a label permutation. -/
theorem sat_step {nodes : List (List ℕ)} {edges : List (List (ℕ × ℕ))} {perms : List ℕ}
    (hsat : satOK nodes edges perms = true) (hperm : perms.all (permOK 6) = true)
    (i : Fin nodes.length) (e : Fin 6 ≃ Fin 6)
    (W : Fam) (B : Finset (Fin 6))
    (hW : stateOf (nodes.getD i.val []) = img e W) (hL : DLegal W B) :
    ∃ i' : Fin nodes.length, ∃ e' : Fin 6 ≃ Fin 6,
      stateOf (nodes.getD i'.val []) = img e' (insert B W) := by
  classical
  have hsat2 := hsat
  simp only [satOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsat2
  have hrow0 := hsat2.2 i.val (List.mem_range.mpr i.isLt)
  simp only [rowOK, Bool.and_eq_true] at hrow0
  obtain ⟨hwf, hchk⟩ := hrow0
  set bs := nodes.getD i.val [] with hbs
  have hLimg : DLegal (img e W) (B.map e.toEmbedding) := legal_img hL
  have hstate : bs.toFinset.image (decode 6) = img e W := by
    simpa [stateOf] using hW
  have hL1 : DLegal (bs.toFinset.image (decode 6)) (B.map e.toEmbedding) := by
    rw [hstate]; exact hLimg
  have hnotstate : B.map e.toEmbedding ∉ bs.toFinset.image (decode 6) := hL1.2.1
  have hlm := legalMask_of_legal hwf hL1.1 hnotstate hL1.2.2
  have hinrange : encode (B.map e.toEmbedding) ∈ List.range 64 := by
    exact List.mem_range.mpr (encode_lt _)
  obtain ⟨⟨target, wg⟩, hatt⟩ := checkScan_sound (List.range 64) (edges.getD i.val []) hchk _
    hinrange hlm
  simp only [attemptOK, Bool.and_eq_true, decide_eq_true_eq] at hatt
  obtain ⟨⟨htarget, hwg⟩, hse⟩ := hatt
  have hp : permOK 6 (perms.getD wg 0) = true := by
    rw [List.getD_eq_getElem _ _ hwg]
    exact List.all_eq_true.mp hperm _ (List.getElem_mem hwg)
  set g := posEquiv (by norm_num : 0 < 6) hp with hg
  refine ⟨⟨target, htarget⟩, e.trans g, ?_⟩
  have h1 : stateOf (nodes.getD target []) =
      (((encode (B.map e.toEmbedding)) :: bs).toFinset.image (decode 6)).image
        (Finset.map g.toEmbedding) := by
    unfold stateOf
    rw [← setEqB_toFinset hse, image_relabel (by norm_num : 0 < 6) hp]
  rw [h1, List.toFinset_cons, image_insert, decode_encode]
  have h2 : bs.toFinset.image (decode 6) = img e W := hW
  rw [h2]
  ext X
  simp only [img, mem_image, mem_insert]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rcases hY with rfl | ⟨Z, hZ, rfl⟩
    · exact ⟨B, Or.inl rfl, by rw [Finset.map_map]; rfl⟩
    · exact ⟨Z, Or.inr hZ, by rw [Finset.map_map]; rfl⟩
  · rintro ⟨Z, hZ, rfl⟩
    rcases hZ with rfl | hZ
    · exact ⟨Z.map e.toEmbedding, Or.inl rfl, by rw [Finset.map_map]; rfl⟩
    · exact ⟨Z.map e.toEmbedding, Or.inr ⟨Z, hZ, rfl⟩, by rw [Finset.map_map]; rfl⟩

end E19PBD6Sat
