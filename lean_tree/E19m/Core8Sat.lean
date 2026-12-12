import E19m.Sat

open E19Sat

def CORE8 : List ℕ := [7, 25, 42, 52, 545, 3602]
def CAND8 : List ℕ := candList CORE8
def CANDC8 : List (ℕ × ℕ) := candCost CAND8
