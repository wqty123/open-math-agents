import E19m.Sat

open E19Sat

def CORE11 : List ℕ := [7, 25, 97, 3201, 170, 212]
def CAND11 : List ℕ := candList CORE11
def CANDC11 : List (ℕ × ℕ) := candCost CAND11
