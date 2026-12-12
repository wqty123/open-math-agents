import E19m.V10Extract
import E19m.V10Data8
import E19m.Core8Sat
import E19m.PackedStatic8
import E19m.PackedTrieSound
import E19m.V10TermExtract

open E19BS E19V7Stream E19V7Parse E19V10Extract E19V10TermExtract E19Sat E19E2E E19CandMask E19PackedStatic E19AtomicMask E19Atomic E19PackedTrieSound

set_option maxRecDepth 100000

namespace E19V10E2EBridge8

def bsAt8 (pos : ℕ) : BS :=
  let q := pos / 2048
  let r := pos % 2048
  let st : BS := {buf:=0,bits:=0,pos:=q*2048,rest:=data10_8.drop q}
  (get st r).2

def permsX8 : List ℕ :=
  ((List.range 96).map fun i => posOfPacked (bits permlib8 (i*52) 52)) ++ [identityPos13]

def extract8 :=
  travLoopXP candM8 candV8 pairT8 candT8 permlib8 headers8 entries8
    allMask8 m3Mask8 m4Mask8 m5Mask8 7 96 105
    526 [TravTask.node [] 0 coreCost8 coreForbid8] (bsAt8 6276) []

def nodesX8 : List (List ℕ × List (ℕ × List ℕ)) := extract8.2.2

def lookupWits : List (List ℕ × List (ℕ × List ℕ)) → List ℕ → List (ℕ × List ℕ)
  | [], _ => []
  | (t,ws) :: ns, u => if t = u then ws else lookupWits ns u

def nodesC8 : List (List ℕ × List (ℕ × List ℕ)) :=
  (collectCatalog headers8 entries8).map fun t => (t, lookupWits nodesX8 t)

def memC8 (t : List ℕ) : Bool := memCat headers8 entries8 t

theorem map_fst_self {α β : Type*} (f : α → β) : ∀ xs : List α,
    ((xs.map fun x => (x, f x)).map Prod.fst) = xs
  | [] => rfl
  | x :: xs => by simp [map_fst_self f xs]

theorem catC8_ok : collectCatalog headers8 entries8 = nodesC8.map Prod.fst := by
  exact (map_fst_self (lookupWits nodesX8) (collectCatalog headers8 entries8)).symm

theorem memC8_ok : ∀ t, memC8 t = true → ∃ ws, (t, ws) ∈ nodesC8 :=
  memCat_hmem catC8_ok

theorem rootC8_ok : memC8 [] = true := by
  decide +kernel

theorem permsX8_ok : permsX8.all (permOK 13) = true := by
  decide +kernel

theorem candX8_ok : CAND8 = candList CORE8 := rfl
theorem candcX8_ok : CANDC8 = candCost CAND8 := rfl

theorem satC8_ok : satOK CORE8 CAND8 CANDC8 permsX8 memC8 nodesC8 = true := by
  decide +kernel

theorem extractC8_ok : extract8.1 = true ∧ nodesX8.length = 142 := by
  decide +kernel

def termExtract8 :=
  let z := parsePerms 19 (bsAt8 13080)
  termLoopX candM8 headers8 entries8 CORE8 z.1 5 105
    526 [TravTask.node [] 0 coreCost8 coreForbid8] z.2 []

def rowsX8 : List (List ℕ × TW) := termExtract8.2.2
def termsX8 : List TW := termsFor (nodesC8.map Prod.fst) rowsX8

theorem termExtractC8_ok : termExtract8.1 = true := by
  decide +kernel

theorem termC8_ok : termOK CORE8 CAND8 (nodesC8.map Prod.fst) termsX8 = true := by
  decide +kernel

/-- End-to-end compact-proofcert bridge for core8. -/
theorem core8_v10_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE8 CAND8 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  e2e satC8_ok candX8_ok candcX8_ok permsX8_ok memC8_ok rootC8_ok termC8_ok
    H hsize hlinear hle5 hcost hsupp hcore

end E19V10E2EBridge8

#print axioms E19V10E2EBridge8.core8_v10_colorable
#print axioms E19V10E2EBridge8.satC8_ok
#print axioms E19V10E2EBridge8.termC8_ok
