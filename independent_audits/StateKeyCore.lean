namespace StateKeyCore

def BASE : Nat := 8192
def SLOTS : Nat := 11

/-- Little-endian base-8192 encoding of a fixed row-slot list. -/
def encodeAux : List Nat → Nat
  | [] => 0
  | m :: ms => m + BASE * encodeAux ms

/-- Decode `fuel` base-8192 digits, least significant digit first. -/
def decodeFuel : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, key => (key % BASE) :: decodeFuel n (key / BASE)

theorem decodeFuel_encodeAux (rows : List Nat)
    (hlt : ∀ m ∈ rows, m < BASE) :
    decodeFuel rows.length (encodeAux rows) = rows := by
  induction rows with
  | nil => rfl
  | cons m ms ih =>
      have hm : m < BASE := hlt m (by simp)
      have hms : ∀ x ∈ ms, x < BASE := by
        intro x hx
        exact hlt x (by simp [hx])
      rw [List.length_cons]
      unfold encodeAux decodeFuel
      have hmod : (m + BASE * encodeAux ms) % BASE = m := by
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt hm
      have hdiv : (m + BASE * encodeAux ms) / BASE = encodeAux ms := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < BASE)]
        rw [Nat.div_eq_of_lt hm]
        simp
      rw [hmod, hdiv, ih hms]

def pad11 (rows : List Nat) : List Nat :=
  rows ++ List.replicate (SLOTS - rows.length) 0

theorem pad11_length (rows : List Nat) (hlen : rows.length ≤ SLOTS) :
    (pad11 rows).length = SLOTS := by
  unfold pad11
  rw [List.length_append, List.length_replicate]
  exact Nat.add_sub_of_le hlen


theorem filter_ne_zero_id (rows : List Nat)
    (hne : ∀ m ∈ rows, m ≠ 0) :
    rows.filter (fun m => m != 0) = rows := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
      have hx : x ≠ 0 := hne x (by simp)
      have hxs : ∀ y ∈ xs, y ≠ 0 := by
        intro y hy
        exact hne y (by simp [hy])
      simp [List.filter, bne_iff_ne.mpr hx, ih hxs]

/-- Fixed-width canonical state key.  Rows must be canonical-order active rows;
zero padding is unambiguous because valid active rows are nonempty. -/
def encodeState (rows : List Nat) : Nat :=
  encodeAux (pad11 rows)

def decodeSlots (key : Nat) : List Nat :=
  decodeFuel SLOTS key

def activeRowsOfKey (key : Nat) : List Nat :=
  (decodeSlots key).filter fun m => m != 0

theorem activeRowsOfKey_encodeState (rows : List Nat)
    (hlen : rows.length ≤ SLOTS)
    (hlt : ∀ m ∈ rows, m < BASE)
    (hne : ∀ m ∈ rows, m ≠ 0) :
    activeRowsOfKey (encodeState rows) = rows := by
  unfold activeRowsOfKey decodeSlots encodeState
  have hltpad : ∀ m ∈ pad11 rows, m < BASE := by
    intro x hx
    unfold pad11 at hx
    rw [List.mem_append] at hx
    cases hx with
    | inl hx => exact hlt x hx
    | inr hx =>
        rw [List.mem_replicate] at hx
        rw [hx.2]
        decide
  have hpadlen := pad11_length rows hlen
  rw [← hpadlen, decodeFuel_encodeAux (pad11 rows) hltpad]
  unfold pad11
  rw [List.filter_append]
  have hzero : (List.replicate (SLOTS - rows.length) 0).filter (fun m => m != 0) = [] := by
    induction (SLOTS - rows.length) with
    | zero => rfl
    | succ n ih => simp [List.replicate, ih]
  rw [hzero, List.append_nil]
  exact filter_ne_zero_id rows hne

#print axioms activeRowsOfKey_encodeState

/-- Fixed-width keys are injective on valid nonzero active-row lists of length at most eleven. -/
theorem encodeState_injective {xs ys : List Nat}
    (hxlen : xs.length ≤ SLOTS) (hylen : ys.length ≤ SLOTS)
    (hxlt : ∀ m ∈ xs, m < BASE) (hylt : ∀ m ∈ ys, m < BASE)
    (hxne : ∀ m ∈ xs, m ≠ 0) (hyne : ∀ m ∈ ys, m ≠ 0)
    (hkey : encodeState xs = encodeState ys) : xs = ys := by
  have hx := activeRowsOfKey_encodeState xs hxlen hxlt hxne
  have hy := activeRowsOfKey_encodeState ys hylen hylt hyne
  rw [← hx, ← hy, hkey]

#print axioms encodeState_injective

end StateKeyCore
