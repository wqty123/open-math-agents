import E19m.TerminalCompute
open E19Sat
namespace BenchColorFast
def colorFastGo (k packed : Nat) : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | b :: bs, i, acc =>
    let c := (packed >>> (3*i)) &&& 7
    if k ≤ c then false
    else if ((b <<< (13*c)) &&& acc) != 0 then false
    else colorFastGo k packed bs (i+1) (acc ||| (b <<< (13*c)))

def colorFastWitness (row : List Nat) (cost payload : Nat) : Bool :=
  let r := min (11 - row.length) ((23 - cost) / 2)
  decide (r < 5) && colorFastGo (5-r) payload row 0 0

def row := [7,19,35,67,131,259,515,1027,2051,4099,8191]
def rep : Nat → Nat → Nat
 | 0,_=>0
 | n+1,acc=> (if colorFastWitness row 20 n then 1 else 0) + rep n ((n+33)%100000)
def bench:=rep 1000 0
theorem ok : bench = 0 := by decide +kernel
end BenchColorFast
