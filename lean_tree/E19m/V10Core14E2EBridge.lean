import E19m.V10Extract
import E19m.V10Data14
import E19m.Core14Sat
import E19m.PackedStatic14
import E19m.PackedTrieSound
import E19m.V10TermExtract

open E19BS E19V7Stream E19V7Parse E19V10Extract E19V10TermExtract E19Sat E19E2E E19CandMask E19PackedStatic E19AtomicMask E19Atomic E19PackedTrieSound

set_option maxRecDepth 100000

namespace E19V10E2EBridge14

def bsAt14 (pos : ℕ) : BS :=
  let q := pos / 2048
  let r := pos % 2048
  let st : BS := {buf:=0,bits:=0,pos:=q*2048,rest:=data10_14.drop q}
  (get st r).2

def permsX14 : List ℕ :=
  ((List.range 69).map fun i => posOfPacked (bits permlib14 (i*52) 52)) ++ [identityPos13]

def extract14 :=
  travLoopXP candM14 candV14 pairT14 candT14 permlib14 headers14 entries14
    allMask14 m3Mask14 m4Mask14 m5Mask14 7 69 111
    319 [TravTask.node [] 0 coreCost14 coreForbid14] (bsAt14 4264) []

def nodesX14 : List (List ℕ × List (ℕ × List ℕ)) := extract14.2.2

def lookupWits : List (List ℕ × List (ℕ × List ℕ)) → List ℕ → List (ℕ × List ℕ)
  | [], _ => []
  | (t,ws) :: ns, u => if t = u then ws else lookupWits ns u

def nodesC14 : List (List ℕ × List (ℕ × List ℕ)) :=
  (collectCatalog headers14 entries14).map fun t => (t, lookupWits nodesX14 t)

def memC14 (t : List ℕ) : Bool := memCat headers14 entries14 t

theorem map_fst_self {α β : Type*} (f : α → β) : ∀ xs : List α,
    ((xs.map fun x => (x, f x)).map Prod.fst) = xs
  | [] => rfl
  | x :: xs => by simp [map_fst_self f xs]

theorem catC14_ok : collectCatalog headers14 entries14 = nodesC14.map Prod.fst := by
  exact (map_fst_self (lookupWits nodesX14) (collectCatalog headers14 entries14)).symm

theorem memC14_ok : ∀ t, memC14 t = true → ∃ ws, (t, ws) ∈ nodesC14 :=
  memCat_hmem catC14_ok

theorem rootC14_ok : memC14 [] = true := by
  decide +kernel

theorem permsX14_ok : permsX14.all (permOK 13) = true := by
  decide +kernel

theorem candX14_ok : CAND14 = candList CORE14 := rfl
theorem candcX14_ok : CANDC14 = candCost CAND14 := rfl

theorem satC14_ok : satOK CORE14 CAND14 CANDC14 permsX14 memC14 nodesC14 = true := by
  decide +kernel

theorem extractC14_ok : extract14.1 = true ∧ nodesX14.length = 73 := by
  decide +kernel

def termExtract14 :=
  let z := parsePerms 18 (bsAt14 8996)
  termLoopX candM14 headers14 entries14 CORE14 z.1 5 111
    319 [TravTask.node [] 0 coreCost14 coreForbid14] z.2 []

def rowsX14 : List (List ℕ × TW) := termExtract14.2.2
def termsX14 : List TW := termsFor (nodesC14.map Prod.fst) rowsX14

theorem termExtractC14_ok : termExtract14.1 = true := by
  decide +kernel

theorem termC14_ok : termOK CORE14 CAND14 (nodesC14.map Prod.fst) termsX14 = true := by
  decide +kernel

/-- End-to-end compact-proofcert bridge for core14. -/
theorem core14_v10_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE14 CAND14 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  e2e satC14_ok candX14_ok candcX14_ok permsX14_ok memC14_ok rootC14_ok termC14_ok
    H hsize hlinear hle5 hcost hsupp hcore

end E19V10E2EBridge14

#print axioms E19V10E2EBridge14.core14_v10_colorable
#print axioms E19V10E2EBridge14.satC14_ok
#print axioms E19V10E2EBridge14.termC14_ok
