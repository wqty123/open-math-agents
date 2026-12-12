import E19m.Sat

open E19Sat

def CORE4 : List ℕ := [7, 25, 97, 385, 170, 338]
def CAND4 : List ℕ := candList CORE4
def CANDC4 : List (ℕ × ℕ) := candCost CAND4
