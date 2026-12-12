import E19m.MiniMod
import E19m.MaskPermutationCore
import E19m.TerminalCompute

/-!
Terminal bridge: proofcert type0 (round-robin `(p u + p v) % n` + block colors)
reduced to the already-proved `modCertOK → colorOK → colored` chain by relabeling
the state with the vertex permutation `p` (encoded with `pos w i`, 5 bits/vertex).
-/

open Finset E19Atomic

namespace E19AtomicMask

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

end E19AtomicMask
