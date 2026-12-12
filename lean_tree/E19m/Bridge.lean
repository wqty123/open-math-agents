import E19m.Mod
import E19m.MaskPermutationCore

/-!
Terminal bridge: proofcert type0 (round-robin `(p u + p v) % n` + block colors)
reduced to the already-proved `modCertOK → colorOK → colored` chain by relabeling
the state with the vertex permutation `p` (encoded with `pos w i`, 5 bits/vertex).
-/

open Finset E19Atomic

namespace E19AtomicMask

/-! ### Bit-level relabeling -/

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
