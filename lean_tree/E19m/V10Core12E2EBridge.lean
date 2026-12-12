import E19m.V10Extract
import E19m.V10Data12
import E19m.Core12Sat
import E19m.PackedStatic12
import E19m.PackedTrieSound
import E19m.V10TermExtract

open E19BS E19V7Stream E19V7Parse E19V10Extract E19V10TermExtract E19Sat E19E2E E19CandMask E19PackedStatic E19AtomicMask E19Atomic E19PackedTrieSound

set_option maxRecDepth 100000

namespace E19V10E2EBridge12

def bsAt12 (pos : ℕ) : BS :=
  let q := pos / 2048
  let r := pos % 2048
  let st : BS := {buf:=0,bits:=0,pos:=q*2048,rest:=data10_12.drop q}
  (get st r).2

def permsX12 : List ℕ :=
  ((List.range 23).map fun i => posOfPacked (bits permlib12 (i*52) 52)) ++ [identityPos13]

def extract12 :=
  travLoopXP candM12 candV12 pairT12 candT12 permlib12 headers12 entries12
    allMask12 m3Mask12 m4Mask12 m5Mask12 5 23 97
    300 [TravTask.node [] 0 coreCost12 coreForbid12] (bsAt12 1412) []

def nodesX12 : List (List ℕ × List (ℕ × List ℕ)) := extract12.2.2

def lookupWits : List (List ℕ × List (ℕ × List ℕ)) → List ℕ → List (ℕ × List ℕ)
  | [], _ => []
  | (t,ws) :: ns, u => if t = u then ws else lookupWits ns u

def nodesC12 : List (List ℕ × List (ℕ × List ℕ)) :=
  (collectCatalog headers12 entries12).map fun t => (t, lookupWits nodesX12 t)

def memC12 (t : List ℕ) : Bool := memCat headers12 entries12 t

theorem map_fst_self {α β : Type*} (f : α → β) : ∀ xs : List α,
    ((xs.map fun x => (x, f x)).map Prod.fst) = xs
  | [] => rfl
  | x :: xs => by simp [map_fst_self f xs]

theorem catC12_ok : collectCatalog headers12 entries12 = nodesC12.map Prod.fst := by
  exact (map_fst_self (lookupWits nodesX12) (collectCatalog headers12 entries12)).symm

theorem memC12_ok : ∀ t, memC12 t = true → ∃ ws, (t, ws) ∈ nodesC12 :=
  memCat_hmem catC12_ok

theorem rootC12_ok : memC12 [] = true := by
  decide +kernel

theorem permsX12_ok : permsX12.all (permOK 13) = true := by
  decide +kernel

theorem candX12_ok : CAND12 = candList CORE12 := rfl
theorem candcX12_ok : CANDC12 = candCost CAND12 := rfl

theorem satC12_ok : satOK CORE12 CAND12 CANDC12 permsX12 memC12 nodesC12 = true := by
  decide +kernel

theorem extractC12_ok : extract12.1 = true ∧ nodesX12.length = 19 := by
  decide +kernel

def termExtract12 :=
  let z := parsePerms 6 (bsAt12 1863)
  termLoopX candM12 headers12 entries12 CORE12 z.1 3 97
    300 [TravTask.node [] 0 coreCost12 coreForbid12] z.2 []

def rowsX12 : List (List ℕ × TW) := termExtract12.2.2
def termsX12 : List TW := termsFor (nodesC12.map Prod.fst) rowsX12

theorem termExtractC12_ok : termExtract12.1 = true := by
  decide +kernel

theorem termC12_ok : termOK CORE12 CAND12 (nodesC12.map Prod.fst) termsX12 = true := by
  decide +kernel

/-- End-to-end compact-proofcert bridge for core12. -/
theorem core12_v10_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE12 CAND12 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  e2e satC12_ok candX12_ok candcX12_ok permsX12_ok memC12_ok rootC12_ok termC12_ok
    H hsize hlinear hle5 hcost hsupp hcore

end E19V10E2EBridge12

#print axioms E19V10E2EBridge12.core12_v10_colorable
#print axioms E19V10E2EBridge12.satC12_ok
#print axioms E19V10E2EBridge12.termC12_ok
