import E19m.E2EQ
import E19m.Core7E2E
import E19m.Mem

open E19Sat E19E2E E19E2EQ E19Mem E19SatQ

set_option maxRecDepth 100000

def QNODES7 : List (List ℕ × List QW) := [
  ([], [(44, 1, []), (76, 1, []), (100, 1, []), (104, 1, []), (193, 1, []), (194, 2, [7]), (196, 1, []), (200, 1, []), (208, 1, []), (224, 1, []), (448, 2, [11]), (552, 1, []), (577, 1, []), (578, 2, [15]), (584, 1, []), (608, 1, []), (704, 1, []), (1036, 1, []), (1090, 1, []), (1092, 1, []), (1096, 1, []), (1104, 1, []), (1216, 1, []), (1538, 1, []), (1544, 1, []), (1600, 1, []), (2060, 2, [24]), (2113, 2, [25]), (2116, 2, [26]), (2120, 2, [27]), (2240, 2, [33]), (2368, 2, [28]), (2561, 2, [34]), (2568, 2, [35]), (2624, 2, [36]), (3076, 1, []), (3080, 1, []), (3136, 1, []), (3584, 1, []), (4288, 1, [])]),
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

theorem qkt7_ok : KT7.toList = QNODES7.map (fun nw => key nw.1) := by decide +kernel
theorem qn7_ok : QNODES7.all (fun nw => nw.1.all (· < 255)) = true := by decide +kernel
theorem qmem7_ok : ∀ t, MEM7 t = true → ∃ gs, (t, gs) ∈ QNODES7 :=
  memK_sound qkt7_ok qn7_ok
theorem qsat7_ok : satQOK CORE7 CAND7 PERMS7 MEM7 QNODES7 = true := by decide +kernel
theorem qterm7_ok : termOK CORE7 CAND7 (QNODES7.map Prod.fst) TERMS7 = true := by decide +kernel

theorem core7Q_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE7 CAND7 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  e2eQ qsat7_ok cand7_ok perms7_ok qmem7_ok root7_ok qterm7_ok H hsize hlinear hle5 hcost hsupp hcore

#print axioms core7Q_colorable
