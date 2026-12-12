import E19m.Sat

open E19Sat

def CORE5 : List ℕ := [7, 25, 266, 1793, 2578, 4620]
def CAND5 : List ℕ := candList CORE5
def CANDC5 : List (ℕ × ℕ) := candCost CAND5
