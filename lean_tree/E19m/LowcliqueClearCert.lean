import E19m.LowcliqueForwardFast2

open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2

namespace E19LowcliqueClearCert

/-- Finite extensional certificate for the lowbit-clearing operation on 13-bit masks. -/
def clearEntryOK (x : Nat) : Bool :=
  ((clear x == 0) == decide (popc x ≤ 1))

def clearOKFrom (start len : Nat) : Bool :=
  ((List.range len).map (· + start)).all clearEntryOK

set_option maxHeartbeats 20000000 in
theorem clearOK_lo : clearOKFrom 0 4096 = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem clearOK_hi : clearOKFrom 4096 4096 = true := by
  decide +kernel

theorem clearEntryOK_of_mem {start len x : Nat}
    (h : clearOKFrom start len = true) (hx : x ∈ (List.range len).map (· + start)) :
    clearEntryOK x = true :=
  (List.all_eq_true.mp h) x hx

theorem clearEntryOK_sound {x : Nat} (h : clearEntryOK x = true) :
    (clear x == 0) = decide (popc x ≤ 1) := by
  unfold clearEntryOK at h
  exact beq_iff_eq.mp h

theorem clear_eq_zero_iff_popc_le_one {x : Nat} (hx : x < 8192) :
    (clear x == 0) = true ↔ popc x ≤ 1 := by
  -- The two 4096 certificate halves are combined by cases.
  by_cases hlo : x < 4096
  · have hm : x ∈ (List.range 4096).map (· + 0) := by
      have hxm : x ∈ List.range 4096 := List.mem_range.mpr hlo
      exact List.mem_map.mpr ⟨x,hxm,by simp⟩
    have hok := clearEntryOK_sound (clearEntryOK_of_mem clearOK_lo hm)
    rw [hok]
    constructor
    · intro h; exact of_decide_eq_true h
    · intro h; exact decide_eq_true h
  · have hb0 : 4096 ≤ x := Nat.le_of_not_gt hlo
    have hlt : x - 4096 < 4096 := Nat.sub_lt_left_of_lt_add hb0 (by simpa using hx)
    have hm : x ∈ (List.range 4096).map (· + 4096) := by
      have hxm : x - 4096 ∈ List.range 4096 := List.mem_range.mpr hlt
      exact List.mem_map.mpr ⟨x - 4096,hxm,by omega⟩
    have hok := clearEntryOK_sound (clearEntryOK_of_mem clearOK_hi hm)
    rw [hok]
    constructor
    · intro h; exact of_decide_eq_true h
    · intro h; exact decide_eq_true h

#print axioms clear_eq_zero_iff_popc_le_one

end E19LowcliqueClearCert
