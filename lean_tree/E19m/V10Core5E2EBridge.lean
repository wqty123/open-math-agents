import E19m.V10Extract
import E19m.V10Data5
import E19m.Core5Sat
import E19m.PackedStatic5
import E19m.PackedTrieSound
import E19m.V10TermExtract

open E19BS E19V7Stream E19V7Parse E19V10Extract E19V10TermExtract E19Sat E19E2E E19CandMask E19PackedStatic E19AtomicMask E19Atomic E19PackedTrieSound

set_option maxRecDepth 100000

namespace E19V10E2EBridge5

def bsAt5 (pos : ℕ) : BS :=
  let q := pos / 2048
  let r := pos % 2048
  let st : BS := {buf:=0,bits:=0,pos:=q*2048,rest:=data10_5.drop q}
  (get st r).2

def permsX5 : List ℕ :=
  ((List.range 32).map fun i => posOfPacked (bits permlib5 (i*52) 52)) ++ [identityPos13]

def extract5 :=
  travLoopXP candM5 candV5 pairT5 candT5 permlib5 headers5 entries5
    allMask5 m3Mask5 m4Mask5 m5Mask5 5 32 96
    300 [TravTask.node [] 0 coreCost5 coreForbid5] (bsAt5 1848) []

def nodesX5 : List (List ℕ × List (ℕ × List ℕ)) := extract5.2.2

def lookupWits : List (List ℕ × List (ℕ × List ℕ)) → List ℕ → List (ℕ × List ℕ)
  | [], _ => []
  | (t,ws) :: ns, u => if t = u then ws else lookupWits ns u

def nodesC5 : List (List ℕ × List (ℕ × List ℕ)) :=
  (collectCatalog headers5 entries5).map fun t => (t, lookupWits nodesX5 t)

def memC5 (t : List ℕ) : Bool := memCat headers5 entries5 t

theorem map_fst_self {α β : Type*} (f : α → β) : ∀ xs : List α,
    ((xs.map fun x => (x, f x)).map Prod.fst) = xs
  | [] => rfl
  | x :: xs => by simp [map_fst_self f xs]

theorem catC5_ok : collectCatalog headers5 entries5 = nodesC5.map Prod.fst := by
  exact (map_fst_self (lookupWits nodesX5) (collectCatalog headers5 entries5)).symm

theorem memC5_ok : ∀ t, memC5 t = true → ∃ ws, (t, ws) ∈ nodesC5 :=
  memCat_hmem catC5_ok

theorem rootC5_ok : memC5 [] = true := by
  decide +kernel

theorem permsX5_ok : permsX5.all (permOK 13) = true := by
  decide +kernel

theorem candX5_ok : CAND5 = candList CORE5 := rfl
theorem candcX5_ok : CANDC5 = candCost CAND5 := rfl

theorem satC5_ok : satOK CORE5 CAND5 CANDC5 permsX5 memC5 nodesC5 = true := by
  decide +kernel

theorem extractC5_ok : extract5.1 = true ∧ nodesX5.length = 15 := by
  decide +kernel

def termExtract5 :=
  let z := parsePerms 3 (bsAt5 2314)
  termLoopX candM5 headers5 entries5 CORE5 z.1 2 96
    300 [TravTask.node [] 0 coreCost5 coreForbid5] z.2 []

def rowsX5 : List (List ℕ × TW) := termExtract5.2.2
def termsX5 : List TW := termsFor (nodesC5.map Prod.fst) rowsX5

theorem termExtractC5_ok : termExtract5.1 = true := by
  decide +kernel

theorem termC5_ok : termOK CORE5 CAND5 (nodesC5.map Prod.fst) termsX5 = true := by
  decide +kernel

/-- End-to-end compact-proofcert bridge for core5. -/
theorem core5_v10_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE5 CAND5 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  e2e satC5_ok candX5_ok candcX5_ok permsX5_ok memC5_ok rootC5_ok termC5_ok
    H hsize hlinear hle5 hcost hsupp hcore

end E19V10E2EBridge5

#print axioms E19V10E2EBridge5.core5_v10_colorable
#print axioms E19V10E2EBridge5.satC5_ok
#print axioms E19V10E2EBridge5.termC5_ok
