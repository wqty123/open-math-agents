import E19m.V10Extract
import E19m.V10Data1
import E19m.Core1Sat
import E19m.PackedStatic1
import E19m.PackedTrieSound
import E19m.V10TermExtract

open E19BS E19V7Stream E19V7Parse E19V10Extract E19V10TermExtract E19Sat E19E2E E19CandMask E19PackedStatic E19AtomicMask E19Atomic E19PackedTrieSound

set_option maxRecDepth 100000

namespace E19V10E2EBridge1

def bsAt1 (pos : ℕ) : BS :=
  let q := pos / 2048
  let r := pos % 2048
  let st : BS := {buf:=0,bits:=0,pos:=q*2048,rest:=data10_1.drop q}
  (get st r).2

def permsX1 : List ℕ :=
  ((List.range 127).map fun i => posOfPacked (bits permlib1 (i*52) 52)) ++ [identityPos13]

def extract1 :=
  travLoopXP candM1 candV1 pairT1 candT1 permlib1 headers1 entries1
    allMask1 m3Mask1 m4Mask1 m5Mask1 7 127 241
    616 [TravTask.node [] 0 coreCost1 coreForbid1] (bsAt1 8292) []

def nodesX1 : List (List ℕ × List (ℕ × List ℕ)) := extract1.2.2

def lookupWits : List (List ℕ × List (ℕ × List ℕ)) → List ℕ → List (ℕ × List ℕ)
  | [], _ => []
  | (t,ws) :: ns, u => if t = u then ws else lookupWits ns u

def nodesC1 : List (List ℕ × List (ℕ × List ℕ)) :=
  (collectCatalog headers1 entries1).map fun t => (t, lookupWits nodesX1 t)

def memC1 (t : List ℕ) : Bool := memCat headers1 entries1 t

theorem map_fst_self {α β : Type*} (f : α → β) : ∀ xs : List α,
    ((xs.map fun x => (x, f x)).map Prod.fst) = xs
  | [] => rfl
  | x :: xs => by simp [map_fst_self f xs]

theorem catC1_ok : collectCatalog headers1 entries1 = nodesC1.map Prod.fst := by
  exact (map_fst_self (lookupWits nodesX1) (collectCatalog headers1 entries1)).symm

theorem memC1_ok : ∀ t, memC1 t = true → ∃ ws, (t, ws) ∈ nodesC1 :=
  memCat_hmem catC1_ok

theorem rootC1_ok : memC1 [] = true := by
  decide +kernel

theorem permsX1_ok : permsX1.all (permOK 13) = true := by
  decide +kernel

theorem candX1_ok : CAND1 = candList CORE1 := rfl
theorem candcX1_ok : CANDC1 = candCost CAND1 := rfl

theorem satC1_ok : satOK CORE1 CAND1 CANDC1 permsX1 memC1 nodesC1 = true := by
  decide +kernel

theorem extractC1_ok : extract1.1 = true ∧ nodesX1.length = 172 := by
  decide +kernel

def termExtract1 :=
  let z := parsePerms 29 (bsAt1 16860)
  termLoopX candM1 headers1 entries1 CORE1 z.1 5 241
    616 [TravTask.node [] 0 coreCost1 coreForbid1] z.2 []

def rowsX1 : List (List ℕ × TW) := termExtract1.2.2
def termsX1 : List TW := termsFor (nodesC1.map Prod.fst) rowsX1

theorem termExtractC1_ok : termExtract1.1 = true := by
  decide +kernel

theorem termC1_ok : termOK CORE1 CAND1 (nodesC1.map Prod.fst) termsX1 = true := by
  decide +kernel

/-- End-to-end compact-proofcert bridge for core1. -/
theorem core1_v10_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE1 CAND1 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  e2e satC1_ok candX1_ok candcX1_ok permsX1_ok memC1_ok rootC1_ok termC1_ok
    H hsize hlinear hle5 hcost hsupp hcore

end E19V10E2EBridge1

#print axioms E19V10E2EBridge1.core1_v10_colorable
#print axioms E19V10E2EBridge1.satC1_ok
#print axioms E19V10E2EBridge1.termC1_ok
