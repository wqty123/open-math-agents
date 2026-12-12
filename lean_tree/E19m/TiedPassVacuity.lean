import E19m.SizeInterMaximality

namespace SizeInterMaximality

/-- If the parent has no line of the candidate size, the tied intersection test is vacuous.
This is the semantic reason the `sz > maxLineSize` scan branch may pass without any argmax witness. -/
theorem tiedPass_of_no_same_size {V : Type} [DecidableEq V]
    (F : Finset (Finset V)) (x : Finset V)
    (hnone : ∀ m ∈ F, m.card ≠ x.card) : TiedPass F x := by
  intro m hm hcard
  exact False.elim ((hnone m hm) hcard)

/-- Under size dominance, absence of same-size parent lines implies the whole scan maximality test. -/
theorem scanPass_of_dominates_no_same_size {V : Type} [DecidableEq V]
    (F : Finset (Finset V)) (x : Finset V)
    (hdom : SizeDominates F x)
    (hnone : ∀ m ∈ F, m.card ≠ x.card) :
    SizeDominates F x ∧ TiedPass F x :=
  ⟨hdom, tiedPass_of_no_same_size F x hnone⟩

/-- Direct scan-order bridge: if every parent line has size at most `msz` and the candidate
is strictly larger, then there is no tied line, hence the scan test passes vacuously. -/
theorem scanPass_of_gt_maxsize {V : Type} [DecidableEq V]
    (F : Finset (Finset V)) (x : Finset V) (msz : Nat)
    (hmax : ∀ m ∈ F, m.card ≤ msz) (hgt : msz < x.card) :
    SizeDominates F x ∧ TiedPass F x := by
  have hdom : SizeDominates F x := by
    intro m hm
    exact Nat.le_trans (hmax m hm) (Nat.le_of_succ_le hgt)
  have hnone : ∀ m ∈ F, m.card ≠ x.card := by
    intro m hm heq
    have hle := hmax m hm
    omega
  exact scanPass_of_dominates_no_same_size F x hdom hnone

theorem maximalSI_insert_of_gt_maxsize {V : Type} [DecidableEq V]
    (F : Finset (Finset V)) (x : Finset V) (msz : Nat) (hx : x ∉ F)
    (hmax : ∀ m ∈ F, m.card ≤ msz) (hgt : msz < x.card) :
    MaximalSI (insert x F) x := by
  exact (pass_iff_maximalSI_insert F x hx).mp (scanPass_of_gt_maxsize F x msz hmax hgt)

#print axioms tiedPass_of_no_same_size
#print axioms scanPass_of_gt_maxsize
#print axioms maximalSI_insert_of_gt_maxsize

end SizeInterMaximality
