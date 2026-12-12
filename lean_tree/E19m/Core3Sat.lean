import E19m.Sat

open E19Sat

def CORE3 : List ℕ := [7, 25, 266, 1793, 2578, 3084]
def CAND3 : List ℕ := candList CORE3
def CANDC3 : List (ℕ × ℕ) := candCost CAND3
