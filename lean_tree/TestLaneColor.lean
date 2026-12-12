import BitplaneFixedColoringReflection
import BitplaneLaneVaryingPermMin

open BitplaneFixedColoringReflection BitplaneLaneVaryingPerm BitplaneScanLogic BitplaneCount4

theorem bval_eq_toNat (b:Bool) : bval b = b.toNat := by
  cases b <;> rfl

example (cb:List Nat) (lane:Nat) : laneColorCB cb lane = digitVal4 cb lane := by
  simp [laneColorCB,digitVal4,getN_eq_listGetD,bval_eq_toNat]
