import SplitCertificateCompute

namespace R2ExactFiveFullFastProto

def testBit (m i : Nat) : Bool := (m >>> i) % 2 = 1
def colorDigit (packed idx : Nat) : Nat := (packed >>> (4 * idx)) % 16

-- 16-bit SWAR popcount; valid for inputs below 2^16.
def popcount16 (x0 : Nat) : Nat :=
  let x1 := x0 - ((x0 >>> 1) &&& 21845)
  let x2 := (x1 &&& 13107) + ((x1 >>> 2) &&& 13107)
  let x3 := (x2 + (x2 >>> 4)) &&& 3855
  ((x3 * 257) >>> 8) % 256

def properStep (acc m c : Nat) : Option Nat :=
  let mm := m <<< (13 * c)
  if (acc &&& mm) = 0 then some (acc + mm) else none

def uncoveredByBlocksGo (nblocks blocks m : Nat) (pos : Nat) : Nat → Bool
  | 0 => false
  | fuel+1 =>
    if pos = nblocks then true
    else
      let b := (blocks >>> (16 * pos)) % 65536
      if (m &&& b) = m then false
      else uncoveredByBlocksGo nblocks blocks m (pos+1) fuel

def linearAgainstPreviousGo (blocks m : Nat) (pos : Nat) : Nat → Bool
  | 0 => true
  | fuel+1 =>
    if pos = 0 then true
    else
      let j := pos - 1
      let b := (blocks >>> (16 * j)) % 65536
      if 1 < popcount16 (m &&& b) then false
      else linearAgainstPreviousGo blocks m j fuel

def scanLargeGo (nblocks blocks packedLarge : Nat) (pos acc cost : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | fuel+1 =>
    if pos = nblocks then some (acc, cost)
    else
      let m := (blocks >>> (16 * pos)) % 65536
      let sz := popcount16 m
      let c := colorDigit packedLarge pos
      if m = 0 || 8192 ≤ m || sz < 3 || 5 < sz || 5 ≤ c then none
      else if ! linearAgainstPreviousGo blocks m pos (pos+1) then none
      else match properStep acc m c with
      | some acc' => scanLargeGo nblocks blocks packedLarge (pos+1) acc' (cost + sz*(sz-1)/2) fuel
      | none => none

def scanPairsGo (npairs pairs packedPair nblocks blocks : Nat) (pos acc last : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 =>
    if pos = npairs then some acc
    else
      let m := (pairs >>> (16 * pos)) % 65536
      let c := colorDigit packedPair pos
      if m = 0 || 8192 ≤ m || popcount16 m != 2 || 13 ≤ c then none
      else if pos != 0 && m ≤ last then none
      else if ! uncoveredByBlocksGo nblocks blocks m 0 (nblocks+1) then none
      else match properStep acc m c with
      | some acc' => scanPairsGo npairs pairs packedPair nblocks blocks (pos+1) acc' m fuel
      | none => none

def r2ExactFiveFullFastOK
    (nblocks npairs blocks pairs packedLarge packedPair : Nat) : Bool :=
  decide ((blocks >>> (16 * nblocks)) = 0) &&
  decide ((packedLarge >>> (4 * nblocks)) = 0) &&
  decide ((pairs >>> (16 * npairs)) = 0) &&
  decide ((packedPair >>> (4 * npairs)) = 0) &&
  match scanLargeGo nblocks blocks packedLarge 0 0 0 (nblocks+1) with
  | none => false
  | some (acc, covered) =>
    decide (covered + npairs = 78) &&
    match scanPairsGo npairs pairs packedPair nblocks blocks 0 acc 0 (npairs+1) with
    | none => false
    | some _ => true

end R2ExactFiveFullFastProto
open R2ExactFiveFullFastProto
example : r2ExactFiveFullFastOK 11 45 6454006930880918564018836037844520337635821441581063 517098974925985724916926026468241346979968733117905309349151822133689111899605552186873694707986476571286160320916373045738839652027976286398198578684874549788749774516934057606946723726932851493532269003663382675476 292111393040 321801313032293664381809726312193405036842042476819813 = true := by
  rfl
