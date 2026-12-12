import E19m.Sat

open E19Sat

def CORE10 : List ℕ := [7, 25, 97, 385, 3585, 682]
def CAND10 : List ℕ := candList CORE10
def CANDC10 : List (ℕ × ℕ) := candCost CAND10
