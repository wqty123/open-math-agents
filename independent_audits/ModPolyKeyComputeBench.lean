import ModPolyInvariantKeyClean

open Finset ModPolyInvariantKey

def maskLine (m : Nat) : Finset (Fin 13) :=
  Finset.univ.filter fun v => m.testBit v.val

def maskFamily (ms : List Nat) : Finset (Finset (Fin 13)) :=
  (ms.map maskLine).toFinset

def fam6 : Finset (Finset (Fin 13)) := maskFamily [7,56,73,448,1537,6145]
def fam11 : Finset (Finset (Fin 13)) := maskFamily [7,56,73,100,138,145,289,448,530,1537,6152]

theorem key6_compute : key fam6 = 3954019851801679345075 := by
  decide +kernel

theorem key11_compute : key fam11 = 4045039862255731711210 := by
  decide +kernel

#print axioms key6_compute
#print axioms key11_compute
