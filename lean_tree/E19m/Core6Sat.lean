import E19m.Sat

open E19Sat

def CORE6 : List ℕ := [7, 25, 97, 1066, 2130, 4172]
def CAND6 : List ℕ := candList CORE6
def CANDC6 : List (ℕ × ℕ) := candCost CAND6
