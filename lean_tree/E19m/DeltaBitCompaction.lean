import Mathlib

namespace E19DeltaBitCompaction

/-- Position after clearing the low `k` delta bits in the stable delta-bit
compaction network.  If an accepted scan lane originally at position `q` has
rank `i`, then `d = q-i`; the formula is `i + 2^k⌊d/2^k⌋`. -/
def curd (d k i : ℕ) : ℕ := i + 2^k * (d / 2^k)

theorem div_pow_succ (d k : ℕ) : d / 2^(k+1) = (d / 2^k) / 2 := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]

/-- One low-to-high delta-bit stage.  If bit `k` of the original displacement
`d` is set, exactly `2^k` is subtracted; otherwise the position is unchanged.
This is the arithmetic fact behind the static mask/shift network. -/
theorem curd_step (d k i : ℕ) :
    curd d (k+1) i = if d / 2^k % 2 = 1 then curd d k i - 2^k else curd d k i := by
  have hdiv : d / 2^(k+1) = (d / 2^k) / 2 := div_pow_succ d k
  have hqmod : 2 * ((d / 2^k) / 2) + (d / 2^k) % 2 = d / 2^k := Nat.div_add_mod (d / 2^k) 2
  set x := (d / 2^k) / 2 with hx
  unfold curd
  by_cases hb : d / 2^k % 2 = 1
  · rw [if_pos hb]
    have hq : d / 2^k = 2 * x + 1 := by omega
    have hmain : i + 2^(k+1) * (d / 2^(k+1)) + 2^k = i + 2^k * (d / 2^k) := by
      rw [hdiv, hq, pow_succ]
      ring_nf
    exact (Nat.sub_eq_of_eq_add hmain.symm).symm
  · have hb0 : d / 2^k % 2 = 0 := by omega
    rw [if_neg hb]
    have hq : d / 2^k = 2 * x := by omega
    rw [hdiv, hq, pow_succ]
    ring_nf

/-- Initially the formula is exactly the original accepted position `q`,
provided `d = q-i` is a genuine non-negative displacement. -/
theorem curd_zero {q i : ℕ} (h : i ≤ q) : curd (q-i) 0 i = q := by
  unfold curd
  rw [pow_zero, Nat.div_one, Nat.one_mul]
  exact Nat.add_sub_of_le h

/-- Cardinality form of the gap property of a strictly increasing finite
sequence of natural positions: moving from index `i` to `j` consumes at least
`j-i` natural positions. -/
theorem strictMono_gap {m : ℕ} {q : Fin m → ℕ} (hq : StrictMono q)
    {i j : Fin m} (hij : i ≤ j) :
    j.val - i.val ≤ q j - q i := by
  have hmono : Monotone q := hq.monotone
  have hqiqj : q i ≤ q j := hmono hij
  let s := Finset.Icc i j
  let t := Finset.Icc (q i) (q j)
  have hsub : s.image q ⊆ t := by
    rw [Finset.image_subset_iff]
    intro x hx
    rw [Finset.mem_Icc] at hx ⊢
    exact ⟨hmono hx.1, hmono hx.2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective s hq.injective, Fin.card_Icc, Nat.card_Icc] at hc
  omega

/-- Every accepted position is at least its rank. -/
theorem strictMono_index_le {m : ℕ} {q : Fin m → ℕ} (hq : StrictMono q) (i : Fin m) :
    i.val ≤ q i := by
  let z : Fin m := ⟨0, Nat.pos_of_ne_zero (by
    intro hm
    exact Fin.elim0 (by simpa [hm] using i))⟩
  have hg := strictMono_gap hq (show z ≤ i from Nat.zero_le i.val)
  have hz : z.val = 0 := rfl
  omega

/-- The displacement `q_i-i` is nondecreasing in rank order.  This is the exact
ordering invariant needed by the low-to-high bit-clearing network. -/
theorem strictMono_delta_mono {m : ℕ} {q : Fin m → ℕ} (hq : StrictMono q)
    {i j : Fin m} (hij : i ≤ j) :
    q i - i.val ≤ q j - j.val := by
  have hgap := strictMono_gap hq hij
  have hqi := strictMono_index_le hq i
  have hqj := strictMono_index_le hq j
  have hijv : i.val ≤ j.val := hij
  have hqiqj : q i ≤ q j := hq.monotone hij
  have hz : ((q i - i.val : ℕ) : ℤ) ≤ ((q j - j.val : ℕ) : ℤ) := by
    rw [Nat.cast_sub hqi, Nat.cast_sub hqj]
    have hgapz : ((j.val - i.val : ℕ) : ℤ) ≤ ((q j - q i : ℕ) : ℤ) := by exact_mod_cast hgap
    rw [Nat.cast_sub hijv, Nat.cast_sub hqiqj] at hgapz
    omega
  exact_mod_cast hz

/-- Positions remain strictly increasing, hence collision-free, after every
low-bit stage.  The hypothesis is precisely monotonicity of the displacement
`q_i-i`, which holds for positions listed in rank order. -/
theorem curd_strictMono {m : ℕ} {q : Fin m → ℕ} (k : ℕ)
    (hdelta : ∀ i j : Fin m, i ≤ j → q i - i.val ≤ q j - j.val) :
    StrictMono fun i : Fin m => curd (q i - i.val) k i.val := by
  intro i j hij
  unfold curd
  exact add_lt_add_of_lt_of_le (show i.val < j.val from hij)
    (Nat.mul_le_mul_left (2^k) (Nat.div_le_div_right (hdelta i j (le_of_lt hij))))

/-- Strictly increasing positions are injective, so no two moving or stationary
lanes can collide in any stage. -/
theorem curd_injective {m : ℕ} {q : Fin m → ℕ} (k : ℕ)
    (hdelta : ∀ i j : Fin m, i ≤ j → q i - i.val ≤ q j - j.val) :
    Function.Injective fun i : Fin m => curd (q i - i.val) k i.val :=
  (curd_strictMono k hdelta).injective

/-- Once all displacement bits have been cleared, the position is exactly the
rank `i`; this is the stable-compaction endpoint. -/
theorem curd_final {d k i : ℕ} (h : d < 2^k) : curd d k i = i := by
  unfold curd
  rw [Nat.div_eq_of_lt h, Nat.mul_zero, add_zero]

/-- Position specialization of stage-wise strict monotonicity: only sortedness
of the original accepted positions is required. -/
theorem curd_strictMono_positions {m : ℕ} {q : Fin m → ℕ} (hq : StrictMono q) (k : ℕ) :
    StrictMono fun i : Fin m => curd (q i - i.val) k i.val :=
  curd_strictMono k (fun _ _ hij => strictMono_delta_mono hq hij)

/-- Position specialization of collision-freeness. -/
theorem curd_injective_positions {m : ℕ} {q : Fin m → ℕ} (hq : StrictMono q) (k : ℕ) :
    Function.Injective fun i : Fin m => curd (q i - i.val) k i.val :=
  (curd_strictMono_positions hq k).injective

#print axioms curd_step
#print axioms curd_zero
#print axioms curd_strictMono
#print axioms curd_injective
#print axioms curd_final
#print axioms strictMono_gap
#print axioms strictMono_index_le
#print axioms strictMono_delta_mono
#print axioms curd_strictMono_positions
#print axioms curd_injective_positions

end E19DeltaBitCompaction
