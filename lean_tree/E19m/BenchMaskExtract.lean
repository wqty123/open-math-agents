import E19m.LFCS13TD10Events
open E19LowcliqueForwardFast2 E19LowcliqueLegalCompute E19Sat
namespace BenchMaskExtract

def lowbit64 (x : Nat) : Nat :=
  let y := x &&& ((1 <<< 64)-1)
  y &&& ((1 <<< 64) - y)

def ctz64 : Nat → Nat → Nat
 | 0, acc => acc
 | n+1, acc =>
   -- input encoded as x shifted? simpler recursive externally
   acc

def log2low : Nat → Nat → Nat
 | 0, acc => acc
 | x+1, acc => acc
-- simple linear ctz by shifting until odd
def ctzSmall (x fuel acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | fuel+1 =>
    if x &&& 1 = 1 then acc else ctzSmall (x >>> 1) fuel (acc+1)

-- this pos update wrong when repeated; use absolute passed pos externally complicated, just simple scan for benchmark

def scanChunk (lo pos fuel : Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | fuel+1 =>
    let acc := if lo &&& 1 = 1 then pos :: acc else acc
    scanChunk (lo >>> 1) (pos+1) fuel acc

def indices64Go (x pos chunks : Nat) (acc : List Nat) : List Nat :=
  match chunks with
  | 0 => acc.reverse
  | chunks+1 =>
    if x = 0 then acc.reverse
    else
      let lo := x &&& ((1 <<< 64)-1)
      let acc := if lo = 0 then acc else scanChunk lo pos 64 acc
      indices64Go (x >>> 64) (pos+64) chunks acc

def indices64 (x : Nat) : List Nat := indices64Go x 0 36 []

def legalCountRowsFast : List Nat → Nat
 |[]=>0
 |rowP::rows=>
   let parent:=unpackP rowP 10
   (indices64 (legalBitsetC parent (costL parent))).length + legalCountRowsFast rows

set_option maxHeartbeats 40000000 in
theorem fastcount : legalCountRowsFast LFCS13TD10Events.rowPs = 793 := by decide +kernel
#print axioms fastcount
end BenchMaskExtract
