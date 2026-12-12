import E19m.V10Extract
import E19m.V10Data11
import E19m.Core11Sat
import E19m.PackedStatic11
import E19m.PackedTrieSound
import E19m.V10TermExtract

open E19BS E19V7Stream E19V7Parse E19V10Extract E19V10TermExtract E19Sat E19E2E E19CandMask E19PackedStatic E19AtomicMask E19Atomic E19PackedTrieSound

set_option maxRecDepth 100000

namespace E19V10E2EBridge11

def bsAt11 (pos : ℕ) : BS :=
  let q := pos / 2048
  let r := pos % 2048
  let st : BS := {buf:=0,bits:=0,pos:=q*2048,rest:=data10_11.drop q}
  (get st r).2

def permsX11 : List ℕ :=
  ((List.range 72).map fun i => posOfPacked (bits permlib11 (i*52) 52)) ++ [identityPos13]

def extract11 :=
  travLoopXP candM11 candV11 pairT11 candT11 permlib11 headers11 entries11
    allMask11 m3Mask11 m4Mask11 m5Mask11 7 72 97
    300 [TravTask.node [] 0 coreCost11 coreForbid11] (bsAt11 3880) []

def nodesX11 : List (List ℕ × List (ℕ × List ℕ)) := extract11.2.2

def lookupWits : List (List ℕ × List (ℕ × List ℕ)) → List ℕ → List (ℕ × List ℕ)
  | [], _ => []
  | (t,ws) :: ns, u => if t = u then ws else lookupWits ns u

def nodesC11 : List (List ℕ × List (ℕ × List ℕ)) :=
  (collectCatalog headers11 entries11).map fun t => (t, lookupWits nodesX11 t)

def memC11 (t : List ℕ) : Bool := memCat headers11 entries11 t

theorem map_fst_self {α β : Type*} (f : α → β) : ∀ xs : List α,
    ((xs.map fun x => (x, f x)).map Prod.fst) = xs
  | [] => rfl
  | x :: xs => by simp [map_fst_self f xs]

theorem catC11_ok : collectCatalog headers11 entries11 = nodesC11.map Prod.fst := by
  exact (map_fst_self (lookupWits nodesX11) (collectCatalog headers11 entries11)).symm

theorem memC11_ok : ∀ t, memC11 t = true → ∃ ws, (t, ws) ∈ nodesC11 :=
  memCat_hmem catC11_ok

theorem rootC11_ok : memC11 [] = true := by
  decide +kernel

theorem permsX11_ok : permsX11.all (permOK 13) = true := by
  decide +kernel

theorem candX11_ok : CAND11 = candList CORE11 := rfl
theorem candcX11_ok : CANDC11 = candCost CAND11 := rfl

theorem satC11_ok : satOK CORE11 CAND11 CANDC11 permsX11 memC11 nodesC11 = true := by
  decide +kernel

theorem extractC11_ok : extract11.1 = true ∧ nodesX11.length = 9 := by
  decide +kernel

def termExtract11 :=
  let z := parsePerms 4 (bsAt11 4559)
  termLoopX candM11 headers11 entries11 CORE11 z.1 2 97
    300 [TravTask.node [] 0 coreCost11 coreForbid11] z.2 []

def rowsX11 : List (List ℕ × TW) := termExtract11.2.2
def termsX11 : List TW := termsFor (nodesC11.map Prod.fst) rowsX11

theorem termExtractC11_ok : termExtract11.1 = true := by
  decide +kernel

theorem termC11_ok : termOK CORE11 CAND11 (nodesC11.map Prod.fst) termsX11 = true := by
  decide +kernel

/-- End-to-end compact-proofcert bridge for core11. -/
theorem core11_v10_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE11 CAND11 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  e2e satC11_ok candX11_ok candcX11_ok permsX11_ok memC11_ok rootC11_ok termC11_ok
    H hsize hlinear hle5 hcost hsupp hcore

end E19V10E2EBridge11

#print axioms E19V10E2EBridge11.core11_v10_colorable
#print axioms E19V10E2EBridge11.satC11_ok
#print axioms E19V10E2EBridge11.termC11_ok
