import E19m.Mod

/-!
Terminal bridge: proofcert type0 (round-robin `(p u + p v) % n` + block colors)
reduced to the already-proved `modCertOK → colorOK → colored` chain by relabeling
the state with the vertex permutation `p` (encoded with `pos w i`, 5 bits/vertex).
-/

open Finset E19Atomic

namespace E19AtomicMask

/-! ### Bit-level relabeling -/

def applyPosGo (w b : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | i :: is, acc => applyPosGo w b is (if b.testBit i then acc ||| (1 <<< pos w i) else acc)

def applyMaskPos (n w b : ℕ) : ℕ := applyPosGo w b (List.range n) 0

theorem testBit_applyPosGo (w b j : ℕ) :
    ∀ (L : List ℕ) (acc : ℕ), (applyPosGo w b L acc).testBit j = true ↔
      acc.testBit j = true ∨ ∃ i ∈ L, b.testBit i = true ∧ pos w i = j := by
  intro L
  induction L with
  | nil => intro acc; simp [applyPosGo]
  | cons i is ih =>
    intro acc
    rw [applyPosGo, ih]
    by_cases hb : b.testBit i = true
    · simp only [hb, if_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨k, hk, hbk, hpk⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i, Or.inl rfl, hb, h⟩
        · exact Or.inr ⟨k, Or.inr hk, hbk, hpk⟩
      · rintro (h | ⟨k, (rfl | hk), hbk, hpk⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hpk)
        · exact Or.inr ⟨k, hk, hbk, hpk⟩
    · simp only [hb, if_false, List.mem_cons]
      constructor
      · rintro (h | ⟨k, hk, hbk, hpk⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, Or.inr hk, hbk, hpk⟩
      · rintro (h | ⟨k, (rfl | hk), hbk, hpk⟩)
        · exact Or.inl h
        · exact absurd hbk hb
        · exact Or.inr ⟨k, hk, hbk, hpk⟩

theorem testBit_applyMaskPos (n w b j : ℕ) :
    (applyMaskPos n w b).testBit j = true ↔ ∃ i < n, b.testBit i = true ∧ pos w i = j := by
  rw [applyMaskPos, testBit_applyPosGo]
  simp [List.mem_range]

/-! ### Semantic permutation from `permOK` -/

def posFun {n : ℕ} (hn : 0 < n) (w : ℕ) (i : Fin n) : Fin n :=
  if h : pos w i.val < n then ⟨pos w i.val, h⟩ else ⟨0, hn⟩

theorem permOK_spec {n w : ℕ} (h : permOK n w = true) :
    (∀ i < n, pos w i < n) ∧ (∀ i < n, ∀ j < n, pos w i = pos w j → i = j) := by
  simp only [permOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  refine ⟨fun i hi => (h i hi).1, fun i hi j hj hij => ?_⟩
  rcases (h i hi).2 j hj with e | e
  · exact e
  · exact absurd hij e

theorem posFun_val {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) (i : Fin n) :
    (posFun hn w i).val = pos w i.val := by
  simp [posFun, (permOK_spec h).1 i.val i.isLt]

theorem posFun_injective {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) :
    Function.Injective (posFun hn w) := by
  intro i j hij
  have := congrArg Fin.val hij
  rw [posFun_val hn h, posFun_val hn h] at this
  exact Fin.ext ((permOK_spec h).2 _ i.isLt _ j.isLt this)

noncomputable def posEquiv {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) : Fin n ≃ Fin n :=
  Equiv.ofBijective (posFun hn w) (Finite.injective_iff_bijective.mp (posFun_injective hn h))

theorem decode_applyMaskPos {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) (b : ℕ) :
    decode n (applyMaskPos n w b) = (decode n b).map (posEquiv hn h).toEmbedding := by
  ext j
  simp only [decode, mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding,
    testBit_applyMaskPos]
  constructor
  · rintro ⟨i, hi, hb, hp⟩
    refine ⟨⟨i, hi⟩, hb, Fin.ext ?_⟩
    show (posFun hn w ⟨i, hi⟩).val = j.val
    rw [posFun_val hn h]; exact hp
  · rintro ⟨i, hb, rfl⟩
    exact ⟨i.val, i.isLt, hb, (posFun_val hn h i).symm⟩

/-! ### `colored` is invariant under vertex relabeling -/

def Colored {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∃ c : Finset (Fin n) → Fin n, ∀ A B, eligible F A → eligible F B → A ≠ B →
    (A ∩ B).Nonempty → c A ≠ c B

theorem colored_of_image {n : ℕ} (e : Fin n ≃ Fin n) (F : Finset (Finset (Fin n)))
    (h : Colored (F.image (Finset.map e.toEmbedding))) : Colored F := by
  classical
  obtain ⟨c, hc⟩ := h
  have elig : ∀ A, eligible F A → eligible (F.image (Finset.map e.toEmbedding)) (A.map e.toEmbedding) := by
    intro A hA
    rcases hA with hA | ⟨h2, hlin⟩
    · exact Or.inl (mem_image_of_mem _ hA)
    · refine Or.inr ⟨by rw [card_map]; exact h2, ?_⟩
      intro U hU
      obtain ⟨U0, hU0, rfl⟩ := mem_image.mp hU
      rw [← map_inter, card_map]
      exact hlin U0 hU0
  refine ⟨fun A => c (A.map e.toEmbedding), ?_⟩
  intro A B hA hB hne hmeet
  exact hc _ _ (elig A hA) (elig B hB) (fun h => hne (map_injective _ h))
    (by rw [← map_inter]; exact hmeet.map)

/-! ### Type0 terminal row checker and its soundness -/

/-- `packed` is NOT stored in the certificate: it is the (untrusted) SDR output
    computed inside the same `decide`, and only rechecked by `modCertOK`. -/
def termRowOK (n w : ℕ) (blocks : List ℕ) (packed : ℕ) : Bool :=
  permOK n w && blocks.all (· < 2 ^ n) &&
    (blocks.map (applyMaskPos n w)).all (· < 2 ^ n) &&
    modCertOK n (blocks.map (applyMaskPos n w)) packed []

theorem image_relabel {n : ℕ} (hn : 0 < n) {w : ℕ} (h : permOK n w = true) (blocks : List ℕ) :
    (blocks.map (applyMaskPos n w)).toFinset.image (decode n) =
      (blocks.toFinset.image (decode n)).image (Finset.map (posEquiv hn h).toEmbedding) := by
  classical
  ext A
  simp only [mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨decode n b, ⟨b, hb, rfl⟩, (decode_applyMaskPos hn h b).symm⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨applyMaskPos n w b, ⟨b, hb, rfl⟩, decode_applyMaskPos hn h b⟩

theorem termRow_sound {n w packed : ℕ} (hn : 0 < n) {blocks : List ℕ}
    (hrow : termRowOK n w blocks packed = true) :
    Colored (blocks.toFinset.image (decode n)) := by
  simp only [termRowOK, Bool.and_eq_true] at hrow
  obtain ⟨⟨⟨hp, _⟩, hb'⟩, hm⟩ := hrow
  have hc := row_colored_groups hn _ _ hb' (modCert_colorOK hm)
  rw [image_relabel hn hp] at hc
  exact colored_of_image _ _ hc

/-- Generic: an untrusted oracle producing `packed`, rechecked. -/
theorem termRow_sound_oracle {n w : ℕ} (hn : 0 < n) {blocks : List ℕ}
    (oracle : ℕ → List ℕ → Option ℕ)
    (h : (match oracle w blocks with
          | some packed => termRowOK n w blocks packed
          | none => false) = true) :
    Colored (blocks.toFinset.image (decode n)) := by
  cases ho : oracle w blocks with
  | none => rw [ho] at h; exact absurd h (by simp)
  | some packed => rw [ho] at h; exact termRow_sound hn h

end E19AtomicMask
