import E19m.V10Extract
import E19m.V10Data10
import E19m.Core10Sat
import E19m.PackedStatic10
import E19m.PackedTrieSound
import E19m.V10TermExtract

open E19BS E19V7Stream E19V7Parse E19V10Extract E19V10TermExtract E19Sat E19E2E E19CandMask E19PackedStatic E19AtomicMask E19Atomic E19PackedTrieSound

set_option maxRecDepth 100000

namespace E19V10E2EBridge10

def bsAt10 (pos : ℕ) : BS :=
  let q := pos / 2048
  let r := pos % 2048
  let st : BS := {buf:=0,bits:=0,pos:=q*2048,rest:=data10_10.drop q}
  (get st r).2

def permsX10 : List ℕ :=
  ((List.range 0).map fun i => posOfPacked (bits permlib10 (i*52) 52)) ++ [identityPos13]

def extract10 :=
  travLoopXP candM10 candV10 pairT10 candT10 permlib10 headers10 entries10
    allMask10 m3Mask10 m4Mask10 m5Mask10 1 0 0
    300 [TravTask.node [] 0 coreCost10 coreForbid10] (bsAt10 65) []

def nodesX10 : List (List ℕ × List (ℕ × List ℕ)) := extract10.2.2

def lookupWits : List (List ℕ × List (ℕ × List ℕ)) → List ℕ → List (ℕ × List ℕ)
  | [], _ => []
  | (t,ws) :: ns, u => if t = u then ws else lookupWits ns u

def nodesC10 : List (List ℕ × List (ℕ × List ℕ)) :=
  (collectCatalog headers10 entries10).map fun t => (t, lookupWits nodesX10 t)

def memC10 (t : List ℕ) : Bool := memCat headers10 entries10 t

theorem map_fst_self {α β : Type*} (f : α → β) : ∀ xs : List α,
    ((xs.map fun x => (x, f x)).map Prod.fst) = xs
  | [] => rfl
  | x :: xs => by simp [map_fst_self f xs]

theorem catC10_ok : collectCatalog headers10 entries10 = nodesC10.map Prod.fst := by
  exact (map_fst_self (lookupWits nodesX10) (collectCatalog headers10 entries10)).symm

theorem memC10_ok : ∀ t, memC10 t = true → ∃ ws, (t, ws) ∈ nodesC10 :=
  memCat_hmem catC10_ok

theorem rootC10_ok : memC10 [] = true := by
  decide +kernel

theorem permsX10_ok : permsX10.all (permOK 13) = true := by
  decide +kernel

theorem candX10_ok : CAND10 = candList CORE10 := rfl
theorem candcX10_ok : CANDC10 = candCost CAND10 := rfl

theorem satC10_ok : satOK CORE10 CAND10 CANDC10 permsX10 memC10 nodesC10 = true := by
  decide +kernel

theorem extractC10_ok : extract10.1 = true ∧ nodesX10.length = 1 := by
  decide +kernel

def termExtract10 :=
  let z := parsePerms 1 (bsAt10 121)
  termLoopX candM10 headers10 entries10 CORE10 z.1 1 0
    300 [TravTask.node [] 0 coreCost10 coreForbid10] z.2 []

def rowsX10 : List (List ℕ × TW) := termExtract10.2.2
def termsX10 : List TW := termsFor (nodesC10.map Prod.fst) rowsX10

theorem termExtractC10_ok : termExtract10.1 = true := by
  decide +kernel

theorem termC10_ok : termOK CORE10 CAND10 (nodesC10.map Prod.fst) termsX10 = true := by
  decide +kernel

/-- End-to-end compact-proofcert bridge for core10. -/
theorem core10_v10_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE10 CAND10 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  e2e satC10_ok candX10_ok candcX10_ok permsX10_ok memC10_ok rootC10_ok termC10_ok
    H hsize hlinear hle5 hcost hsupp hcore

end E19V10E2EBridge10

#print axioms E19V10E2EBridge10.core10_v10_colorable
#print axioms E19V10E2EBridge10.satC10_ok
#print axioms E19V10E2EBridge10.termC10_ok
