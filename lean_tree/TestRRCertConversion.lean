import E19m.Bridge

open E19Atomic E19AtomicMask

def testBlocks : List Nat := [7,25,97,898,1153,6401]
def testW : Nat := 10459828938867053699
def testPacked : Nat := 369428680

example : termRowOK 13 testW testBlocks testPacked = true := by decide +kernel
