import E19m.Sat

open E19Sat

def CORE12 : List ℕ := [7, 25, 97, 554, 1100, 3585]
def CAND12 : List ℕ := candList CORE12
def CANDC12 : List (ℕ × ℕ) := candCost CAND12
