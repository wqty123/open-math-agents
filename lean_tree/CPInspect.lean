import BitplaneCompare4
import Mathlib.Data.Nat.Bitwise

namespace CounterPlaneTest
open BitplaneCompare4
def counterPlane : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, v =>
      if v = n then
        fullMask (2^n) <<< (2^n)
      else if v < n then
        let p := counterPlane n v
        p ||| (p <<< (2^n))
      else
        0
example (v : Nat) : counterPlane 0 v = 0 := rfl
example (n v : Nat) : counterPlane (n+1) v =
  (if v = n then fullMask (2^n) <<< (2^n)
   else if v < n then
     let p := counterPlane n v
     p ||| (p <<< (2^n))
   else 0) := rfl
end CounterPlaneTest