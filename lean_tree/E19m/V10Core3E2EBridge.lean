import E19m.V10Extract
import E19m.V10Data3
import E19m.Core3Sat
import E19m.PackedStatic3
import E19m.PackedTrieSound
import E19m.V10TermExtract

open E19BS E19V7Stream E19V7Parse E19V10Extract E19V10TermExtract E19Sat E19E2E E19CandMask E19PackedStatic E19AtomicMask E19Atomic E19PackedTrieSound

set_option maxRecDepth 100000

namespace E19V10E2EBridge3

def bsAt3 (pos : ℕ) : BS :=
  let q := pos / 2048
  let r := pos % 2048
  let st : BS := {buf:=0,bits:=0,pos:=q*2048,rest:=data10_3.drop q}
  (get st r).2

def permsX3 : List ℕ :=
  ((List.range 59).map fun i => posOfPacked (bits permlib3 (i*52) 52)) ++ [identityPos13]

def extract3 :=
  travLoopXP candM3 candV3 pairT3 candT3 permlib3 headers3 entries3
    allMask3 m3Mask3 m4Mask3 m5Mask3 6 59 95
    300 [TravTask.node [] 0 coreCost3 coreForbid3] (bsAt3 3204) []

def nodesX3 : List (List ℕ × List (ℕ × List ℕ)) := extract3.2.2

def lookupWits : List (List ℕ × List (ℕ × List ℕ)) → List ℕ → List (ℕ × List ℕ)
  | [], _ => []
  | (t,ws) :: ns, u => if t = u then ws else lookupWits ns u

def nodesC3 : List (List ℕ × List (ℕ × List ℕ)) :=
  (collectCatalog headers3 entries3).map fun t => (t, lookupWits nodesX3 t)

def memC3 (t : List ℕ) : Bool := memCat headers3 entries3 t

theorem map_fst_self {α β : Type*} (f : α → β) : ∀ xs : List α,
    ((xs.map fun x => (x, f x)).map Prod.fst) = xs
  | [] => rfl
  | x :: xs => by simp [map_fst_self f xs]

theorem catC3_ok : collectCatalog headers3 entries3 = nodesC3.map Prod.fst := by
  exact (map_fst_self (lookupWits nodesX3) (collectCatalog headers3 entries3)).symm

theorem memC3_ok : ∀ t, memC3 t = true → ∃ ws, (t, ws) ∈ nodesC3 :=
  memCat_hmem catC3_ok

theorem rootC3_ok : memC3 [] = true := by
  decide +kernel

theorem permsX3_ok : permsX3.all (permOK 13) = true := by
  decide +kernel

theorem candX3_ok : CAND3 = candList CORE3 := rfl
theorem candcX3_ok : CANDC3 = candCost CAND3 := rfl

theorem satC3_ok : satOK CORE3 CAND3 CANDC3 permsX3 memC3 nodesC3 = true := by
  decide +kernel

theorem extractC3_ok : extract3.1 = true ∧ nodesX3.length = 9 := by
  decide +kernel

def termExtract3 :=
  let z := parsePerms 1 (bsAt3 3782)
  termLoopX candM3 headers3 entries3 CORE3 z.1 1 95
    300 [TravTask.node [] 0 coreCost3 coreForbid3] z.2 []

def rowsX3 : List (List ℕ × TW) := termExtract3.2.2
def termsX3 : List TW := termsFor (nodesC3.map Prod.fst) rowsX3

theorem termExtractC3_ok : termExtract3.1 = true := by
  decide +kernel

theorem termC3_ok : termOK CORE3 CAND3 (nodesC3.map Prod.fst) termsX3 = true := by
  decide +kernel

/-- End-to-end compact-proofcert bridge for core3. -/
theorem core3_v10_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE3 CAND3 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  e2e satC3_ok candX3_ok candcX3_ok permsX3_ok memC3_ok rootC3_ok termC3_ok
    H hsize hlinear hle5 hcost hsupp hcore

end E19V10E2EBridge3

#print axioms E19V10E2EBridge3.core3_v10_colorable
#print axioms E19V10E2EBridge3.satC3_ok
#print axioms E19V10E2EBridge3.termC3_ok
