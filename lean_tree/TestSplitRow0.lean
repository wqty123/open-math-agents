import E19m.SplitCompute

open E19Split

def testLarge : List Nat := [7, 25, 97, 898, 1153, 6401]
def testW : Nat := 14242953856993628192
def testPacked : Nat := 1170504958582936302422560051229813020841596591176375029908578560553822869

example : splitRowOK 13 testW testLarge testPacked = true := by decide +kernel
