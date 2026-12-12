import E19m.CyclicTerminalOracle

open E19CyclicTerminalOracle
open E19Atomic E19AtomicMask

def blocks0 : List Nat := [7,56,73,448,1537,6145]
def w0 : Nat := 0x13300342c87524a2

theorem cyclic_row0_ok :
    (match cyclicOracle 13 w0 blocks0 with
     | some packed => termRowOK 13 w0 blocks0 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row0_colored : Colored (blocks0.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w0) (blocks:=blocks0) (by decide : 0 < 13) cyclic_row0_ok

#print axioms cyclic_row0_ok
#print axioms cyclic_row0_colored
