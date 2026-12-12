import E19m.Quotient

/-!
Bit-mask semantics for proofcert v6/v7 unused-vertex grouping.
-/

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19GroupBits

def comp13 (sup : ℕ) : ℕ := 8191 ^^^ sup
def outMask (sup b : ℕ) : ℕ := b &&& comp13 sup

/-- Boolean equality of the unused-vertex equivalence class key. -/
def sameUnused (sup a b : ℕ) : Bool :=
  decide ((a &&& sup) = (b &&& sup)) &&
    decide (popc (outMask sup a) = popc (outMask sup b))

theorem decode_and13 (a b : ℕ) :
    decode 13 (a &&& b) = decode 13 a ∩ decode 13 b := by
  ext i
  simp [decode, Nat.testBit_and]

theorem decode_out13 (sup a : ℕ) :
    decode 13 (outMask sup a) = decode 13 a \ decode 13 sup := by
  ext i
  have hbit : (8191 : ℕ).testBit i.val = true := by
    rw [show (8191 : ℕ) = 2 ^ 13 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
    simp [i.isLt]
  simp only [outMask, comp13, decode, mem_filter, mem_univ, true_and, mem_sdiff,
    Nat.testBit_and, Nat.testBit_xor, hbit]
  cases ha : a.testBit i.val <;> cases hs : sup.testBit i.val <;> simp [ha, hs]

theorem sameUnused_spec {sup a b : ℕ} (h : sameUnused sup a b = true) :
    decode 13 a ∩ decode 13 sup = decode 13 b ∩ decode 13 sup ∧
      (decode 13 a \ decode 13 sup).card = (decode 13 b \ decode 13 sup).card := by
  simp only [sameUnused, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hi, hc⟩ := h
  constructor
  · have hdi := congrArg (decode 13) hi
    simpa [decode_and13] using hdi
  · have hcard : popc (outMask sup a) = popc (outMask sup b) := hc
    rw [← card_decode (outMask sup a), ← card_decode (outMask sup b)] at hcard
    simpa [decode_out13] using hcard

/-- Same-class bitmasks satisfy the premises of the support-fixing permutation theorem,
when `sup` is the exact support mask of the current family. -/
theorem sameUnused_transport {W : Finset (Finset (Fin 13))} {sup a b : ℕ}
    (hsup : decode 13 sup = W.biUnion id) (h : sameUnused sup a b = true) :
    ∃ σ : Equiv.Perm (Fin 13),
      (insert (decode 13 a) W).image (fun U => U.map σ.toEmbedding) =
        insert (decode 13 b) W := by
  obtain ⟨hi, hc⟩ := sameUnused_spec h
  have hWS : ∀ U ∈ W, U ⊆ decode 13 sup := by
    rw [hsup]
    intro U hU x hx
    exact mem_biUnion.2 ⟨U, hU, hx⟩
  have hi' : decode 13 a ∩ decode 13 sup = decode 13 b ∩ decode 13 sup := hi
  have hc' : (decode 13 a \ decode 13 sup).card = (decode 13 b \ decode 13 sup).card := hc
  obtain ⟨σ, _hfix, _hmap, himg⟩ :=
    Erdos19.exists_perm_insert_family_fixing (decode 13 sup) (decode 13 a) (decode 13 b) W
      hi' hc' hWS
  exact ⟨σ, himg⟩



theorem sameUnused_symm {sup a b : ℕ} (h : sameUnused sup a b = true) :
    sameUnused sup b a = true := by
  simp only [sameUnused, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

theorem sameUnused_trans {sup a b c : ℕ}
    (hab : sameUnused sup a b = true) (hbc : sameUnused sup b c = true) :
    sameUnused sup a c = true := by
  simp only [sameUnused, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
  exact ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

/-- Bitmask-key version of representative transport: if the representative insertion is covered
up to relabeling and `sameUnused` accepts another candidate mask, that candidate is covered too. -/
theorem transport_rep_step_sameUnused {Z W : Finset (Finset (Fin 13))} {sup a b : ℕ}
    {e1 : Fin 13 ≃ Fin 13}
    (hsup : decode 13 sup = W.biUnion id)
    (hrep : Z = img e1 (insert (decode 13 a) W))
    (hsame : sameUnused sup a b = true) :
    ∃ e2 : Fin 13 ≃ Fin 13, Z = img e2 (insert (decode 13 b) W) := by
  obtain ⟨hi, hc⟩ := sameUnused_spec hsame
  rw [hsup] at hi hc
  exact E19Quotient.transport_rep_step_unused hrep hi hc

/-- Bitmask-key direct-child version. -/
theorem transport_rep_state_sameUnused {Z W : Finset (Finset (Fin 13))} {sup a b : ℕ}
    (hsup : decode 13 sup = W.biUnion id)
    (hrep : Z = insert (decode 13 a) W)
    (hsame : sameUnused sup a b = true) :
    ∃ e2 : Fin 13 ≃ Fin 13, Z = img e2 (insert (decode 13 b) W) := by
  obtain ⟨hi, hc⟩ := sameUnused_spec hsame
  rw [hsup] at hi hc
  exact E19Quotient.transport_rep_state_unused hrep hi hc

end E19GroupBits
