import E19m.Sat
import E19m.TerminalCompute
import E19m.Term0

/-!
End-to-end: saturation checker + type0 terminal checker + anchored list induction
⇒ every large family containing a copy of the core is properly 13-colorable.
-/

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19E2E

abbrev Fam := Finset (Finset (Fin 13))

/-! ### Anchored induction (order-free; same shape as `reach_large_family`) -/

theorem reach_large_family {ι : Type*} (states : ι → Fam) (L : Fam → Finset (Fin 13) → Prop)
    (hstep : ∀ i (e : Fin 13 ≃ Fin 13) W B, states i = img e W → L W B →
      ∃ i' e', states i' = img e' (insert B W))
    {C H : Fam} {i0 : ι} {e0 : Fin 13 ≃ Fin 13} (hroot : states i0 = img e0 C) (hCH : C ⊆ H)
    (hleg : ∀ W B, W ⊆ H → B ∈ H → B ∉ W → L W B) :
    ∃ i e, states i = img e H := by
  classical
  have key : ∀ S : Fam, S ⊆ H → ∃ i e, states i = img e (C ∪ S) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨i0, e0, by simpa using hroot⟩
    | @insert B S hB ih =>
      intro hS
      obtain ⟨i, e, hi⟩ := ih (subset_trans (subset_insert _ _) hS)
      have hBH : B ∈ H := hS (mem_insert_self _ _)
      by_cases hBC : B ∈ C ∪ S
      · exact ⟨i, e, by rw [union_insert, insert_eq_of_mem hBC]; exact hi⟩
      · obtain ⟨i', e', h'⟩ := hstep i e _ B hi
          (hleg _ B (union_subset hCH (subset_trans (subset_insert _ _) hS)) hBH hBC)
        exact ⟨i', e', by rw [union_insert]; exact h'⟩
  obtain ⟨i, e, h⟩ := key H subset_rfl
  exact ⟨i, e, by rwa [union_eq_right.mpr hCH] at h⟩

/-! ### Concrete legality from global family properties -/

theorem legal_of_family {H : Fam} (hsz : ∀ A ∈ H, 3 ≤ A.card ∧ A.card ≤ 5)
    (hlin : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) (hcost : costF H ≤ 23) :
    ∀ W B, W ⊆ H → B ∈ H → B ∉ W → Legal W B := by
  intro W B hW hB hBW
  refine ⟨(hsz B hB).1, (hsz B hB).2, ?_, ?_⟩
  · intro U hU
    exact hlin B hB U (hW hU) (fun h => hBW (h ▸ hU))
  · have : costF (insert B W) ≤ costF H :=
      Finset.sum_le_sum_of_subset (insert_subset hB hW)
    unfold costF at this hcost ⊢
    rw [sum_insert hBW] at this
    omega

/-! ### Support -/

theorem testBit_supBits (i : ℕ) : ∀ bs : List ℕ,
    (supBits bs).testBit i = true ↔ ∃ u ∈ bs, u.testBit i = true := by
  intro bs
  induction bs with
  | nil => simp [supBits]
  | cons u bs ih =>
    simp only [supBits, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp

theorem decode_supBits (bs : List ℕ) :
    decode 13 (supBits bs) = (bs.toFinset.image (decode 13)).biUnion id := by
  ext i
  simp only [decode, mem_filter, mem_univ, true_and, testBit_supBits, mem_biUnion, mem_image,
    List.mem_toFinset, id]
  constructor
  · rintro ⟨u, hu, hb⟩; exact ⟨decode 13 u, ⟨u, hu, rfl⟩, by simp [decode, hb]⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, hi⟩; exact ⟨u, hu, by simpa [decode] using hi⟩

theorem card_supp_img (e : Fin 13 ≃ Fin 13) (F : Fam) :
    ((img e F).biUnion id).card = (F.biUnion id).card := by
  have : (img e F).biUnion id = (F.biUnion id).map e.toEmbedding := by
    ext x
    simp only [img, mem_biUnion, mem_image, id, mem_map]
    constructor
    · rintro ⟨_, ⟨U, hU, rfl⟩, hx⟩
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact ⟨y, ⟨U, hU, hy⟩, rfl⟩
    · rintro ⟨y, ⟨U, hU, hy⟩, rfl⟩
      exact ⟨U.map e.toEmbedding, ⟨U, hU, rfl⟩, mem_map_of_mem _ hy⟩
  rw [this, card_map]

/-! ### Terminal checker over all support-valid nodes -/

def supBig (bs : List ℕ) : Bool := decide (12 ≤ popc (supBits bs))

/-- Terminal witness per catalog node (aligned with the node list).
  `none`: node not support-saturated; `t0 w packed`: round-robin type0 with relabeling `w`
  and the certificate-supplied injective large-block color assignment `packed`;
  `t1 packed ov`: explicit large-block colors and explicit colors `ov` for every uncovered pair. -/
inductive TW
  | none
  | t0 (w packed : ℕ)
  | t1 (packed : ℕ) (ov : List (ℕ × ℕ × ℕ))

def checkType1 (blocks : List ℕ) (packed : ℕ) (ov : List (ℕ × ℕ × ℕ)) : Bool :=
  blocks.all (· < 2 ^ 13) && modCertOK 13 blocks packed ov

theorem checkType1_sound {blocks : List ℕ} {packed : ℕ} {ov : List (ℕ × ℕ × ℕ)}
    (h : checkType1 blocks packed ov = true) : Colored (blocks.toFinset.image (decode 13)) := by
  simp only [checkType1, Bool.and_eq_true] at h
  exact row_colored_groups (by norm_num) _ _ h.1 (modCert_colorOK h.2)

def termRow (core candL : List ℕ) (t : List ℕ) : TW → Bool
  | .none => !supBig (blocksOf core candL t)
  | .t0 w packed => termRowOK 13 w (blocksOf core candL t) packed
  | .t1 packed ov => checkType1 (blocksOf core candL t) packed ov

def termOK (core candL : List ℕ) : List (List ℕ) → List TW → Bool
  | [], [] => true
  | t :: ts, w :: ws => termRow core candL t w && termOK core candL ts ws
  | _, _ => false

theorem termRow_sound {core candL : List ℕ} {t : List ℕ} {w : TW}
    (h : termRow core candL t w = true) (hb : supBig (blocksOf core candL t) = true) :
    Colored (stateOf core candL t) := by
  cases w with
  | none => simp [termRow, hb] at h
  | t0 w packed => exact E19AtomicMask.termRow_sound (by norm_num) h
  | t1 packed ov => exact checkType1_sound h

theorem termOK_sound {core candL : List ℕ} :
    ∀ {keys : List (List ℕ)} {terms : List TW}, termOK core candL keys terms = true →
    ∀ {t : List ℕ}, t ∈ keys → supBig (blocksOf core candL t) = true →
      Colored (stateOf core candL t)
  | [], _, _, t, ht, _ => by simp at ht
  | _ :: _, [], h, _, _, _ => by simp [termOK] at h
  | k :: ks, w :: ws, h, t, ht, hb => by
    simp only [termOK, Bool.and_eq_true] at h
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact termRow_sound h.1 hb
    · exact termOK_sound h.2 ht' hb

/-! ### End-to-end -/

theorem img_symm_img (σ : Fin 13 ≃ Fin 13) (F : Fam) : img σ.symm (img σ F) = F := by
  simp only [img, image_image]
  conv_rhs => rw [← image_id (s := F)]
  apply image_congr
  intro A _
  simp [Finset.map_map]

theorem e2e {core candL : List ℕ} {candC : List (ℕ × ℕ)} {perms : List ℕ} {mem : List ℕ → Bool}
    {nodes : List (List ℕ × List (ℕ × List ℕ))} {terms : List TW}
    (hsat : satOK core candL candC perms mem nodes = true) (hc : candL = candList core)
    (hcc : candC = candCost candL) (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ ws, (t, ws) ∈ nodes) (hroot : mem [] = true)
    (hterm : termOK core candL (nodes.map Prod.fst) terms = true)
    (H : Fam) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf core candL []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  classical
  set Hl := H.filter (fun A => 3 ≤ A.card) with hHl
  obtain ⟨σ, hσ⟩ := hcore
  let states : {t // mem t = true} → Fam := fun t => stateOf core candL t.val
  have hstep : ∀ (i : {t // mem t = true}) (e : Fin 13 ≃ Fin 13) W B, states i = img e W → Legal W B →
      ∃ i' e', states i' = img e' (insert B W) := by
    intro i e W B h hL
    obtain ⟨t', hm', e', h'⟩ := sat_step hsat hc hcc hperm hmem i.val i.property e W B h hL
    exact ⟨⟨t', hm'⟩, e', h'⟩
  have hlegal := legal_of_family (H := Hl)
    (fun A hA => ⟨(mem_filter.mp hA).2, hle5 A hA⟩)
    (fun A hA B hB hne => hlinear A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne) hcost
  obtain ⟨⟨t, ht⟩, e, hte⟩ := reach_large_family states Legal hstep (i0 := ⟨[], hroot⟩)
    (e0 := σ.symm) (C := img σ (stateOf core candL [])) (H := Hl)
    (by simp only [states]; rw [img_symm_img]) hσ hlegal
  have hbig : supBig (blocksOf core candL t) = true := by
    have h1 : popc (supBits (blocksOf core candL t)) = ((stateOf core candL t).biUnion id).card := by
      rw [← card_decode, decode_supBits]; rfl
    have h2 : stateOf core candL t = img e Hl := hte
    simp only [supBig, decide_eq_true_eq, h1, h2, card_supp_img]
    exact hsupp
  have hkey : t ∈ nodes.map Prod.fst := by
    obtain ⟨ws, hws⟩ := hmem t ht
    exact List.mem_map.mpr ⟨(t, ws), hws, rfl⟩
  let states' : {t // t ∈ nodes.map Prod.fst ∧ supBig (blocksOf core candL t) = true} → Fam :=
    fun t => stateOf core candL t.val
  exact color_of_reached states' (fun i => termOK_sound hterm i.property.1 i.property.2)
    H hsize hlinear ⟨⟨t, hkey, hbig⟩, e, hte⟩

end E19E2E
