import E19m.TerminalCompute
open E19Sat
namespace BenchColor5
abbrev U5 := Nat × Nat × Nat × Nat × Nat
def getU (u:U5) (c:Nat) : Nat :=
 if c=0 then u.1 else if c=1 then u.2.1 else if c=2 then u.2.2.1 else if c=3 then u.2.2.2.1 else u.2.2.2.2
def setU (u:U5) (c x:Nat) : U5 :=
 if c=0 then (x,u.2.1,u.2.2.1,u.2.2.2.1,u.2.2.2.2)
 else if c=1 then (u.1,x,u.2.2.1,u.2.2.2.1,u.2.2.2.2)
 else if c=2 then (u.1,u.2.1,x,u.2.2.2.1,u.2.2.2.2)
 else if c=3 then (u.1,u.2.1,u.2.2.1,x,u.2.2.2.2)
 else (u.1,u.2.1,u.2.2.1,u.2.2.2.1,x)
def color5Go (k packed : Nat) : List Nat → Nat → U5 → Bool
 | [],_,_=>true
 | b::bs,i,u =>
   let c:=(packed >>> (3*i)) &&& 7
   if k ≤ c then false
   else if (b &&& getU u c) != 0 then false
   else color5Go k packed bs (i+1) (setU u c ((getU u c) ||| b))
def color5Witness row cost payload :=
 let r:=min (11-row.length) ((23-cost)/2)
 decide (r<5) && color5Go (5-r) payload row 0 (0,0,0,0,0)
def row := [7,19,35,67,131,259,515,1027,2051,4099,8191]
def rep : Nat → Nat → Nat
 |0,_=>0
 |n+1,acc=>(if color5Witness row 20 n then 1 else 0)+rep n ((n+33)%100000)
def bench:=rep 1000 0
theorem ok : bench = 0 := by decide +kernel
end BenchColor5
