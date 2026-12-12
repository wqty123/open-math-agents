import E19m.Sat

open E19Sat

def CORE14 : List ℕ := [7, 25, 97, 385, 1537, 682]
def CAND14 : List ℕ := candList CORE14
def CANDC14 : List (ℕ × ℕ) := candCost CAND14
