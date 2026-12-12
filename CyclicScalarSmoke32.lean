import E19m.CyclicTerminalOracle

open E19CyclicTerminalOracle
open E19Atomic E19AtomicMask

def blocks0 : List Nat := [7,56,73,448,1537,6145]
def w0 : Nat := 0x13300342c87524a2
def blocks1 : List Nat := [7,56,73,448,1537,2058]
def w1 : Nat := 0x83086060564514e9
def blocks2 : List Nat := [7,56,73,448,1537,2562]
def w2 : Nat := 0x83086060564514e9
def blocks3 : List Nat := [7,56,73,448,1537,6152]
def w3 : Nat := 0xc3ad032854649002
def blocks4 : List Nat := [7,56,137,448,1537,2120]
def w4 : Nat := 0x75a0ca1952460041
def blocks5 : List Nat := [7,56,193,776,1041,2057]
def w5 : Nat := 0x75a0ca1952460041
def blocks6 : List Nat := [7,56,74,448,1537,2057]
def w6 : Nat := 0xc3ad032854649002
def blocks7 : List Nat := [7,56,448,522,1537,2057]
def w7 : Nat := 0x358945310e10250c
def blocks8 : List Nat := [7,56,193,776,1042,2057]
def w8 : Nat := 0xb488a019d4c0a0c4
def blocks9 : List Nat := [7,56,193,776,1090,2057]
def w9 : Nat := 0x10246b130e5428c4
def blocks10 : List Nat := [7,56,448,1537,2057,2562]
def w10 : Nat := 0x86254110d6521cc0
def blocks11 : List Nat := [7,56,193,769,3073,4105]
def w11 : Nat := 0x75a0ca1952460041
def blocks12 : List Nat := [7,56,193,776,3073,4105]
def w12 : Nat := 0x75a0ca1952460041
def blocks13 : List Nat := [7,56,448,1537,2058,4105]
def w13 : Nat := 0x13300342c87524a2
def blocks14 : List Nat := [7,56,448,1537,2562,4105]
def w14 : Nat := 0x11150a5b0e919880
def blocks15 : List Nat := [7,56,448,1537,2120,4105]
def w15 : Nat := 0xc3ad032854649002
def blocks16 : List Nat := [7,56,81,448,1537,2057]
def w16 : Nat := 0x4624e832c0308945
def blocks17 : List Nat := [7,56,81,448,3584,4105]
def w17 : Nat := 0x30ac875218928046
def blocks18 : List Nat := [7,56,81,448,1537,2058]
def w18 : Nat := 0x4624e832c0308945
def blocks19 : List Nat := [7,56,81,448,1537,6152]
def w19 : Nat := 0xc3ad032854649002
def blocks20 : List Nat := [7,56,73,145,448,3584]
def w20 : Nat := 0x1521265806711584
def blocks21 : List Nat := [7,56,145,448,1537,2120]
def w21 : Nat := 0xb488a019d4c0a0c4
def blocks22 : List Nat := [7,56,193,273,776,3073]
def w22 : Nat := 0x75a0ca1952460041
def blocks23 : List Nat := [7,56,73,448,529,3584]
def w23 : Nat := 0x262c65400c74a824
def blocks24 : List Nat := [7,56,193,769,1033,2065]
def w24 : Nat := 0x44a027600c22a86b
def blocks25 : List Nat := [7,56,448,521,1089,2065]
def w25 : Nat := 0x100d68230ca11527
def blocks26 : List Nat := [7,56,74,448,1537,2065]
def w26 : Nat := 0x101d6418928628c5
def blocks27 : List Nat := [7,56,448,522,1537,2065]
def w27 : Nat := 0x25a0a70914019989
def blocks28 : List Nat := [7,56,448,1537,2058,2065]
def w28 : Nat := 0xc3ad032854649002
def blocks29 : List Nat := [7,56,448,521,1042,2065]
def w29 : Nat := 0x100d68230ca11527
def blocks30 : List Nat := [7,56,193,776,1042,2065]
def w30 : Nat := 0x75a0ca1952460041
def blocks31 : List Nat := [7,56,193,776,1090,2065]
def w31 : Nat := 0x548ce05850a33044

theorem cyclic_row0_ok :
    (match cyclicOracle 13 w0 blocks0 with
     | some packed => termRowOK 13 w0 blocks0 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row0_colored : Colored (blocks0.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w0) (blocks:=blocks0) (by decide : 0 < 13) cyclic_row0_ok

theorem cyclic_row1_ok :
    (match cyclicOracle 13 w1 blocks1 with
     | some packed => termRowOK 13 w1 blocks1 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row1_colored : Colored (blocks1.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w1) (blocks:=blocks1) (by decide : 0 < 13) cyclic_row1_ok

theorem cyclic_row2_ok :
    (match cyclicOracle 13 w2 blocks2 with
     | some packed => termRowOK 13 w2 blocks2 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row2_colored : Colored (blocks2.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w2) (blocks:=blocks2) (by decide : 0 < 13) cyclic_row2_ok

theorem cyclic_row3_ok :
    (match cyclicOracle 13 w3 blocks3 with
     | some packed => termRowOK 13 w3 blocks3 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row3_colored : Colored (blocks3.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w3) (blocks:=blocks3) (by decide : 0 < 13) cyclic_row3_ok

theorem cyclic_row4_ok :
    (match cyclicOracle 13 w4 blocks4 with
     | some packed => termRowOK 13 w4 blocks4 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row4_colored : Colored (blocks4.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w4) (blocks:=blocks4) (by decide : 0 < 13) cyclic_row4_ok

theorem cyclic_row5_ok :
    (match cyclicOracle 13 w5 blocks5 with
     | some packed => termRowOK 13 w5 blocks5 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row5_colored : Colored (blocks5.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w5) (blocks:=blocks5) (by decide : 0 < 13) cyclic_row5_ok

theorem cyclic_row6_ok :
    (match cyclicOracle 13 w6 blocks6 with
     | some packed => termRowOK 13 w6 blocks6 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row6_colored : Colored (blocks6.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w6) (blocks:=blocks6) (by decide : 0 < 13) cyclic_row6_ok

theorem cyclic_row7_ok :
    (match cyclicOracle 13 w7 blocks7 with
     | some packed => termRowOK 13 w7 blocks7 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row7_colored : Colored (blocks7.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w7) (blocks:=blocks7) (by decide : 0 < 13) cyclic_row7_ok

theorem cyclic_row8_ok :
    (match cyclicOracle 13 w8 blocks8 with
     | some packed => termRowOK 13 w8 blocks8 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row8_colored : Colored (blocks8.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w8) (blocks:=blocks8) (by decide : 0 < 13) cyclic_row8_ok

theorem cyclic_row9_ok :
    (match cyclicOracle 13 w9 blocks9 with
     | some packed => termRowOK 13 w9 blocks9 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row9_colored : Colored (blocks9.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w9) (blocks:=blocks9) (by decide : 0 < 13) cyclic_row9_ok

theorem cyclic_row10_ok :
    (match cyclicOracle 13 w10 blocks10 with
     | some packed => termRowOK 13 w10 blocks10 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row10_colored : Colored (blocks10.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w10) (blocks:=blocks10) (by decide : 0 < 13) cyclic_row10_ok

theorem cyclic_row11_ok :
    (match cyclicOracle 13 w11 blocks11 with
     | some packed => termRowOK 13 w11 blocks11 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row11_colored : Colored (blocks11.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w11) (blocks:=blocks11) (by decide : 0 < 13) cyclic_row11_ok

theorem cyclic_row12_ok :
    (match cyclicOracle 13 w12 blocks12 with
     | some packed => termRowOK 13 w12 blocks12 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row12_colored : Colored (blocks12.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w12) (blocks:=blocks12) (by decide : 0 < 13) cyclic_row12_ok

theorem cyclic_row13_ok :
    (match cyclicOracle 13 w13 blocks13 with
     | some packed => termRowOK 13 w13 blocks13 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row13_colored : Colored (blocks13.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w13) (blocks:=blocks13) (by decide : 0 < 13) cyclic_row13_ok

theorem cyclic_row14_ok :
    (match cyclicOracle 13 w14 blocks14 with
     | some packed => termRowOK 13 w14 blocks14 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row14_colored : Colored (blocks14.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w14) (blocks:=blocks14) (by decide : 0 < 13) cyclic_row14_ok

theorem cyclic_row15_ok :
    (match cyclicOracle 13 w15 blocks15 with
     | some packed => termRowOK 13 w15 blocks15 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row15_colored : Colored (blocks15.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w15) (blocks:=blocks15) (by decide : 0 < 13) cyclic_row15_ok

theorem cyclic_row16_ok :
    (match cyclicOracle 13 w16 blocks16 with
     | some packed => termRowOK 13 w16 blocks16 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row16_colored : Colored (blocks16.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w16) (blocks:=blocks16) (by decide : 0 < 13) cyclic_row16_ok

theorem cyclic_row17_ok :
    (match cyclicOracle 13 w17 blocks17 with
     | some packed => termRowOK 13 w17 blocks17 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row17_colored : Colored (blocks17.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w17) (blocks:=blocks17) (by decide : 0 < 13) cyclic_row17_ok

theorem cyclic_row18_ok :
    (match cyclicOracle 13 w18 blocks18 with
     | some packed => termRowOK 13 w18 blocks18 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row18_colored : Colored (blocks18.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w18) (blocks:=blocks18) (by decide : 0 < 13) cyclic_row18_ok

theorem cyclic_row19_ok :
    (match cyclicOracle 13 w19 blocks19 with
     | some packed => termRowOK 13 w19 blocks19 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row19_colored : Colored (blocks19.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w19) (blocks:=blocks19) (by decide : 0 < 13) cyclic_row19_ok

theorem cyclic_row20_ok :
    (match cyclicOracle 13 w20 blocks20 with
     | some packed => termRowOK 13 w20 blocks20 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row20_colored : Colored (blocks20.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w20) (blocks:=blocks20) (by decide : 0 < 13) cyclic_row20_ok

theorem cyclic_row21_ok :
    (match cyclicOracle 13 w21 blocks21 with
     | some packed => termRowOK 13 w21 blocks21 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row21_colored : Colored (blocks21.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w21) (blocks:=blocks21) (by decide : 0 < 13) cyclic_row21_ok

theorem cyclic_row22_ok :
    (match cyclicOracle 13 w22 blocks22 with
     | some packed => termRowOK 13 w22 blocks22 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row22_colored : Colored (blocks22.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w22) (blocks:=blocks22) (by decide : 0 < 13) cyclic_row22_ok

theorem cyclic_row23_ok :
    (match cyclicOracle 13 w23 blocks23 with
     | some packed => termRowOK 13 w23 blocks23 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row23_colored : Colored (blocks23.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w23) (blocks:=blocks23) (by decide : 0 < 13) cyclic_row23_ok

theorem cyclic_row24_ok :
    (match cyclicOracle 13 w24 blocks24 with
     | some packed => termRowOK 13 w24 blocks24 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row24_colored : Colored (blocks24.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w24) (blocks:=blocks24) (by decide : 0 < 13) cyclic_row24_ok

theorem cyclic_row25_ok :
    (match cyclicOracle 13 w25 blocks25 with
     | some packed => termRowOK 13 w25 blocks25 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row25_colored : Colored (blocks25.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w25) (blocks:=blocks25) (by decide : 0 < 13) cyclic_row25_ok

theorem cyclic_row26_ok :
    (match cyclicOracle 13 w26 blocks26 with
     | some packed => termRowOK 13 w26 blocks26 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row26_colored : Colored (blocks26.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w26) (blocks:=blocks26) (by decide : 0 < 13) cyclic_row26_ok

theorem cyclic_row27_ok :
    (match cyclicOracle 13 w27 blocks27 with
     | some packed => termRowOK 13 w27 blocks27 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row27_colored : Colored (blocks27.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w27) (blocks:=blocks27) (by decide : 0 < 13) cyclic_row27_ok

theorem cyclic_row28_ok :
    (match cyclicOracle 13 w28 blocks28 with
     | some packed => termRowOK 13 w28 blocks28 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row28_colored : Colored (blocks28.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w28) (blocks:=blocks28) (by decide : 0 < 13) cyclic_row28_ok

theorem cyclic_row29_ok :
    (match cyclicOracle 13 w29 blocks29 with
     | some packed => termRowOK 13 w29 blocks29 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row29_colored : Colored (blocks29.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w29) (blocks:=blocks29) (by decide : 0 < 13) cyclic_row29_ok

theorem cyclic_row30_ok :
    (match cyclicOracle 13 w30 blocks30 with
     | some packed => termRowOK 13 w30 blocks30 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row30_colored : Colored (blocks30.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w30) (blocks:=blocks30) (by decide : 0 < 13) cyclic_row30_ok

theorem cyclic_row31_ok :
    (match cyclicOracle 13 w31 blocks31 with
     | some packed => termRowOK 13 w31 blocks31 packed
     | none => false) = true := by
  decide +kernel

theorem cyclic_row31_colored : Colored (blocks31.toFinset.image (decode 13)) :=
  cyclicOracle_sound (n:=13) (w:=w31) (blocks:=blocks31) (by decide : 0 < 13) cyclic_row31_ok

#print axioms cyclic_row0_colored
#print axioms cyclic_row31_colored