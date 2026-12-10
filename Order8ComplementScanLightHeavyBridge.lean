import Order8ComplementScanFormat
import Order8ComplementScanLightCommon

namespace Order8ComplementScanBridge

theorem pairAt_first_val_eq_light (p : Nat) (hp : p < 28) :
    (Order8ComplementBitmask.pairAt p).1.val = (Order8ComplementScanLight.pairAt p).1 := by
  interval_cases p <;> decide

theorem pairAt_second_val_eq_light (p : Nat) (hp : p < 28) :
    (Order8ComplementBitmask.pairAt p).2.val = (Order8ComplementScanLight.pairAt p).2 := by
  interval_cases p <;> decide

theorem popcount8_light_eq_heavy (vm : Nat) :
    Order8ComplementScanLight.popcount8 vm = Order8BitDFS.popcount8 vm := by
  rfl

theorem countP_congr_of_mem (l : List Nat) (f g : Nat → Bool)
    (h : ∀ x ∈ l, f x = g x) : l.countP f = l.countP g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx : f x = g x := h x (by simp)
      have hrest : xs.countP f = xs.countP g := by
        apply ih
        intro y hy
        exact h y (by simp [hy])
      simp [List.countP_cons, hx, hrest]

theorem incidentEdgePos_light_eq_heavy (p v : Nat) (hp : p < 28) :
    Order8ComplementScanLight.incidentEdgePos p v = Order8ComplementBitmask.incidentEdgePos p v := by
  simp [Order8ComplementScanLight.incidentEdgePos, Order8ComplementBitmask.incidentEdgePos,
    ← pairAt_first_val_eq_light p hp, ← pairAt_second_val_eq_light p hp]

theorem degreeMask_light_eq_heavy (em v : Nat) :
    Order8ComplementScanLight.degreeMask em v = Order8ComplementBitmask.degreeMask em v := by
  unfold Order8ComplementScanLight.degreeMask Order8ComplementBitmask.degreeMask
  apply countP_congr_of_mem
  intro p hp
  have hi := incidentEdgePos_light_eq_heavy p v (List.mem_range.mp hp)
  cases hbit : em.testBit p <;> cases hi2 : Order8ComplementScanLight.incidentEdgePos p v <;>
    cases hi3 : Order8ComplementBitmask.incidentEdgePos p v <;> simp [hi2,hi3] at hi ⊢

theorem list_all_congr_of_mem (l : List Nat) (f g : Nat → Bool)
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx : f x = g x := h x (by simp)
      have hrest : xs.all f = xs.all g := by
        apply ih
        intro y hy
        exact h y (by simp [hy])
      simp [hx,hrest]

theorem independent6ScanOk_light_eq_heavy (decided present vm : Nat) :
    Order8ComplementScanLight.independent6ScanOk decided present vm =
      Order8ComplementBitmask.independent6ScanOk decided present vm := by
  unfold Order8ComplementScanLight.independent6ScanOk Order8ComplementBitmask.independent6ScanOk
  rw [popcount8_light_eq_heavy vm]
  congr 1

theorem cliqueMaskOk_light_eq_heavy (emask vm : Nat) :
    Order8ComplementScanLight.cliqueMaskOk emask vm =
      Order8ComplementBitmask.cliqueMaskOk emask vm := by
  unfold Order8ComplementScanLight.cliqueMaskOk Order8ComplementBitmask.cliqueMaskOk
  apply list_all_congr_of_mem
  intro p hp
  have hp28 := List.mem_range.mp hp
  simp [Order8ComplementScanLight.cliquePairOk, Order8ComplementBitmask.cliquePairOk,
    ← pairAt_first_val_eq_light p hp28, ← pairAt_second_val_eq_light p hp28]

theorem cover5MasksOk_light_eq_heavy (emask : Nat) (cms : List Nat) :
    Order8ComplementScanLight.cover5MasksOk emask cms =
      Order8ComplementBitmask.cover5MasksOk emask cms := by
  unfold Order8ComplementScanLight.cover5MasksOk Order8ComplementBitmask.cover5MasksOk
  congr 1

theorem nib_light_eq_heavy (x v : Nat) :
    Order8BitDFS.nib x v = Order8ComplementScanLight.nib x v := by
  rfl

theorem permValid_light_eq_heavy (perm : Nat) :
    Order8ComplementScanLight.permValid perm =
      Order8ComplementBitmask.permValid perm := by
  rfl

theorem canonicalComplementAdjNat_eq_heavy_fin (u v : Fin 8) :
    Order8ComplementScanLight.canonicalComplementAdjNat u.val v.val =
      Order8CriticalCensus.canonicalComplementAdj u v := by
  fin_cases u <;> fin_cases v <;> decide

theorem canonicalIsoMaskOk_light_eq_heavy (emask perm : Nat) :
    Order8ComplementScanLight.canonicalIsoMaskOk emask perm =
      Order8ComplementBitmask.canonicalIsoMaskOk emask perm := by
  unfold Order8ComplementScanLight.canonicalIsoMaskOk Order8ComplementBitmask.canonicalIsoMaskOk
  rw [permValid_light_eq_heavy perm]
  cases hpv : Order8ComplementBitmask.permValid perm
  · simp
  · simp
    apply list_all_congr_of_mem
    intro p hp
    have hp28 := List.mem_range.mp hp
    have h1 := pairAt_first_val_eq_light p hp28
    have h2 := pairAt_second_val_eq_light p hp28
    have hv1 : (Order8ComplementBitmask.permFin perm (Order8ComplementBitmask.pairAt p).1).val =
        Order8ComplementScanLight.nib perm (Order8ComplementScanLight.pairAt p).1 := by
      rw [Order8ComplementBitmask.permFin_val_of_permValid perm hpv, h1, nib_light_eq_heavy]
    have hv2 : (Order8ComplementBitmask.permFin perm (Order8ComplementBitmask.pairAt p).2).val =
        Order8ComplementScanLight.nib perm (Order8ComplementScanLight.pairAt p).2 := by
      rw [Order8ComplementBitmask.permFin_val_of_permValid perm hpv, h2, nib_light_eq_heavy]
    have hadj := canonicalComplementAdjNat_eq_heavy_fin
      (Order8ComplementBitmask.permFin perm (Order8ComplementBitmask.pairAt p).1)
      (Order8ComplementBitmask.permFin perm (Order8ComplementBitmask.pairAt p).2)
    rw [hv1,hv2] at hadj
    simp [hadj]

def lightNodeToHeavy : Order8ComplementScanLight.CNode → Order8ComplementBitmask.CNode
  | .invalid => .invalid
  | .independent vm => .independent vm
  | .cover c0 c1 c2 c3 c4 => .cover c0 c1 c2 c3 c4
  | .canonical perm => .canonical perm
  | .branch e absent present => .branch e (lightNodeToHeavy absent) (lightNodeToHeavy present)

theorem fullDecided_light_eq_heavy :
    Order8ComplementScanLight.fullDecided = Order8ComplementBitmask.fullDecided := rfl

theorem validCNode_light_eq_heavy :
    ∀ fuel decided present node,
      Order8ComplementScanLight.validCNode fuel decided present node =
        Order8ComplementBitmask.validCNode fuel decided present (lightNodeToHeavy node) := by
  intro fuel
  induction fuel with
  | zero =>
      intro decided present node
      cases node <;> rfl
  | succ fuel ih =>
      intro decided present node
      cases node with
      | invalid =>
          simp [Order8ComplementScanLight.validCNode, Order8ComplementBitmask.validCNode,
            lightNodeToHeavy, degreeMask_light_eq_heavy]
      | independent vm =>
          simp [Order8ComplementScanLight.validCNode, Order8ComplementBitmask.validCNode,
            lightNodeToHeavy, independent6ScanOk_light_eq_heavy]
      | cover c0 c1 c2 c3 c4 =>
          simp [Order8ComplementScanLight.validCNode, Order8ComplementBitmask.validCNode,
            lightNodeToHeavy, cover5MasksOk_light_eq_heavy]
      | canonical perm =>
          simp [Order8ComplementScanLight.validCNode, Order8ComplementBitmask.validCNode,
            lightNodeToHeavy, fullDecided_light_eq_heavy, canonicalIsoMaskOk_light_eq_heavy]
      | branch e absent childPresent =>
          simp [Order8ComplementScanLight.validCNode, Order8ComplementBitmask.validCNode,
            lightNodeToHeavy, ih]

end Order8ComplementScanBridge
