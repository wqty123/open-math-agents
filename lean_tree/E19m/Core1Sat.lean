import E19m.Sat

open E19Sat

def CORE1 : List ℕ := [7, 25, 42, 52, 1554, 2572]
def CAND1 : List ℕ := candList CORE1
def CANDC1 : List (ℕ × ℕ) := candCost CAND1
