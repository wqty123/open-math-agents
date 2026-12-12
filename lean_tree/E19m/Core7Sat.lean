import E19m.Sat
import E19m.Mem

open E19Sat E19Mem

set_option maxRecDepth 100000

def CORE7 : List ℕ := [7, 25, 266, 788, 1313, 2098]
def CAND7 : List ℕ := candList CORE7
def CANDC7 : List (ℕ × ℕ) := candCost CAND7
def PERMS7 : List ℕ := [14242959524133701664, 14242959490847705120, 14208052228979263489, 14208052195693266945, 7325430669365053472, 7290523374210615297, 8478352172898158624, 8478351973182179360, 8443444877743720449, 8443444678027741185]
def NODES7 : List (List ℕ × List (ℕ × List ℕ)) := [
  ([], [(0, [0]), (0, [1]), (0, [2]), (0, [3]), (1, [1]), (1, [2]), (1, [3]), (0, [7]), (2, [7]), (0, [9]), (0, [10]), (0, [11]), (0, [12]), (2, [11]), (0, [14]), (0, [15]), (2, [15]), (0, [17]), (0, [18]), (1, [15]), (3, [15]), (1, [17]), (1, [18]), (0, [23]), (0, [24]), (0, [25]), (0, [26]), (0, [27]), (0, [28]), (1, [25]), (1, [26]), (1, [27]), (1, [28]), (0, [33]), (0, [34]), (0, [35]), (0, [36]), (1, [36]), (2, [24]), (2, [25]), (2, [26]), (2, [27]), (3, [25]), (3, [26]), (3, [27]), (2, [33]), (2, [28]), (3, [28]), (2, [34]), (2, [35]), (2, [36]), (3, [36]), (0, [52]), (0, [53]), (0, [54]), (1, [54]), (0, [56]), (4, [1]), (4, [2]), (4, [3]), (6, [7]), (8, [7]), (6, [9]), (6, [10]), (6, [11]), (6, [12]), (7, [7]), (9, [7]), (7, [9]), (7, [10]), (7, [11]), (7, [12]), (0, [72]), (8, [11]), (9, [11]), (4, [15]), (5, [15]), (4, [17]), (4, [18]), (6, [23]), (7, [23]), (4, [25]), (4, [26]), (4, [27]), (4, [28]), (6, [33]), (7, [33]), (4, [36]), (5, [25]), (5, [26]), (5, [27]), (8, [33]), (9, [33]), (5, [28]), (5, [36]), (4, [54])]),
  ([0], []),
  ([1], []),
  ([2], []),
  ([3], []),
  ([7], []),
  ([9], []),
  ([10], []),
  ([11], []),
  ([12], []),
  ([14], []),
  ([15], []),
  ([17], []),
  ([18], []),
  ([23], []),
  ([24], []),
  ([25], []),
  ([26], []),
  ([27], []),
  ([28], []),
  ([33], []),
  ([34], []),
  ([35], []),
  ([36], []),
  ([52], []),
  ([53], []),
  ([54], []),
  ([56], []),
  ([72], [])
]
def KT7 : KT := (.node (.node (.node (.node (.node .leaf 0 .leaf) 1 (.node .leaf 2 .leaf)) 3 (.node (.node .leaf 4 .leaf) 8 (.node .leaf 10 .leaf))) 11 (.node (.node (.node .leaf 12 .leaf) 13 (.node .leaf 15 .leaf)) 16 (.node (.node .leaf 18 .leaf) 19 .leaf))) 24 (.node (.node (.node (.node .leaf 25 .leaf) 26 (.node .leaf 27 .leaf)) 28 (.node (.node .leaf 29 .leaf) 34 (.node .leaf 35 .leaf))) 36 (.node (.node (.node .leaf 37 .leaf) 53 (.node .leaf 54 .leaf)) 55 (.node (.node .leaf 57 .leaf) 73 .leaf))))
def MEM7 (t : List ℕ) : Bool := memK KT7 t
theorem cand7_ok : CAND7 = candList CORE7 := rfl
theorem kt7_ok : KT7.toList = NODES7.map (fun nw => key nw.1) := by decide +kernel
theorem n7_ok : NODES7.all (fun nw => nw.1.all (· < 255)) = true := by decide +kernel
theorem mem7_ok : ∀ t, MEM7 t = true → ∃ ws, (t, ws) ∈ NODES7 :=
  memK_sound kt7_ok n7_ok
theorem candc7_ok : CANDC7 = candCost CAND7 := rfl
theorem perms7_ok : PERMS7.all (E19AtomicMask.permOK 13) = true := by decide +kernel
theorem root7_ok : MEM7 [] = true := by decide +kernel
theorem sat7_0 : satOK CORE7 CAND7 CANDC7 PERMS7 MEM7 ((NODES7.drop 0).take 100) = true := by decide +kernel
theorem sat7_all : satOK CORE7 CAND7 CANDC7 PERMS7 MEM7 NODES7 = true := by
  have h := sat7_0
  rwa [List.drop_zero, List.take_of_length_le (by decide +kernel)] at h
