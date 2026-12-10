import SplitCertificateCompute

/-!
Lower-bound kernel-cost prototype: explicit packed large/pair line masks and colors.
This measures color validation without pair-coverage reconstruction or input-legality checks.
-/

namespace R2ExactFiveLinestream13Pack

def testBit (m i : Nat) : Bool := (m >>> i) % 2 = 1
def colorDigit (packed idx : Nat) : Nat := (packed >>> (4 * idx)) % 16

def properStep (acc m c : Nat) : Option Nat :=
  let mm := m <<< (13 * c)
  if (acc &&& mm) = 0 then some (acc + mm) else none

def scanLargeGo (nblocks blocks packedLarge : Nat) (pos acc : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 =>
    if pos = nblocks then some acc
    else
      let m := (blocks >>> (13 * pos)) % 8192
      let c := colorDigit packedLarge pos
      if 5 ≤ c then none
      else match properStep acc m c with
      | some acc' => scanLargeGo nblocks blocks packedLarge (pos+1) acc' fuel
      | none => none

def scanPairLinesGo (npairs pairs packedPair : Nat) (pos acc : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 =>
    if pos = npairs then some acc
    else
      let m := (pairs >>> (13 * pos)) % 8192
      let c := colorDigit packedPair pos
      if 13 ≤ c then none
      else match properStep acc m c with
      | some acc' => scanPairLinesGo npairs pairs packedPair (pos+1) acc' fuel
      | none => none

def r2ExactFiveLinestream13PackOK
    (nblocks npairs blocks pairs packedLarge packedPair : Nat) : Bool :=
  decide ((blocks >>> (13 * nblocks)) = 0) &&
  decide ((packedLarge >>> (4 * nblocks)) = 0) &&
  decide ((pairs >>> (13 * npairs)) = 0) &&
  match scanLargeGo nblocks blocks packedLarge 0 0 (nblocks+1) with
  | none => false
  | some acc =>
    match scanPairLinesGo npairs pairs packedPair 0 acc (npairs+1) with
    | none => false
    | some _ => (packedPair >>> (4 * npairs)) = 0

end R2ExactFiveLinestream13Pack
