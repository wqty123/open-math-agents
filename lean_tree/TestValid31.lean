import L3Bucket31Coverage
import MaskValidReflect

namespace TestValid31
open Finset E19Atomic E19AtomicMask BiglineFamilyBasic L3Bucket31Coverage

example : ValidBigline (([] : List Nat).toFinset.image (decode 13)) := by
  apply MaskValidReflect.validBigline_of_validBlocksBits
  decide +kernel
example : ValidBigline (([31] : List Nat).toFinset.image (decode 13)) := by
  apply MaskValidReflect.validBigline_of_validBlocksBits
  decide +kernel
example : ValidBigline (([31,481] : List Nat).toFinset.image (decode 13)) := by
  apply MaskValidReflect.validBigline_of_validBlocksBits
  decide +kernel
example : ValidBigline (([31,992] : List Nat).toFinset.image (decode 13)) := by
  apply MaskValidReflect.validBigline_of_validBlocksBits
  decide +kernel

example : (([] : List Nat).toFinset.image (decode 13)).card = 0 := by decide +kernel
example : (([31] : List Nat).toFinset.image (decode 13)).card = 1 := by decide +kernel
example : (([31,481] : List Nat).toFinset.image (decode 13)).card = 2 := by decide +kernel
example : (([31,992] : List Nat).toFinset.image (decode 13)).card = 2 := by decide +kernel
end TestValid31
