import E19m.V10Extract
import E19m.V10Data6
import E19m.Core6Sat
import E19m.PackedStatic6
import E19m.PackedTrieSound
import E19m.V10TermExtract

open E19BS E19V7Stream E19V7Parse E19V10Extract E19V10TermExtract E19Sat E19E2E E19CandMask E19PackedStatic E19AtomicMask E19Atomic E19PackedTrieSound

set_option maxRecDepth 100000

namespace E19V10E2EBridge6

def bsAt6 (pos : ℕ) : BS :=
  let q := pos / 2048
  let r := pos % 2048
  let st : BS := {buf:=0,bits:=0,pos:=q*2048,rest:=data10_6.drop q}
  (get st r).2

def permsX6 : List ℕ :=
  ((List.range 32).map fun i => posOfPacked (bits permlib6 (i*52) 52)) ++ [identityPos13]

def extract6 :=
  travLoopXP candM6 candV6 pairT6 candT6 permlib6 headers6 entries6
    allMask6 m3Mask6 m4Mask6 m5Mask6 5 32 96
    300 [TravTask.node [] 0 coreCost6 coreForbid6] (bsAt6 1856) []

def nodesX6 : List (List ℕ × List (ℕ × List ℕ)) := extract6.2.2

def lookupWits : List (List ℕ × List (ℕ × List ℕ)) → List ℕ → List (ℕ × List ℕ)
  | [], _ => []
  | (t,ws) :: ns, u => if t = u then ws else lookupWits ns u

def nodesC6 : List (List ℕ × List (ℕ × List ℕ)) :=
  (collectCatalog headers6 entries6).map fun t => (t, lookupWits nodesX6 t)

def memC6 (t : List ℕ) : Bool := memCat headers6 entries6 t

theorem map_fst_self {α β : Type*} (f : α → β) : ∀ xs : List α,
    ((xs.map fun x => (x, f x)).map Prod.fst) = xs
  | [] => rfl
  | x :: xs => by simp [map_fst_self f xs]

theorem catC6_ok : collectCatalog headers6 entries6 = nodesC6.map Prod.fst := by
  exact (map_fst_self (lookupWits nodesX6) (collectCatalog headers6 entries6)).symm

theorem memC6_ok : ∀ t, memC6 t = true → ∃ ws, (t, ws) ∈ nodesC6 :=
  memCat_hmem catC6_ok

theorem rootC6_ok : memC6 [] = true := by
  decide +kernel

theorem permsX6_ok : permsX6.all (permOK 13) = true := by
  decide +kernel

theorem candX6_ok : CAND6 = candList CORE6 := rfl
theorem candcX6_ok : CANDC6 = candCost CAND6 := rfl

theorem satC6_ok : satOK CORE6 CAND6 CANDC6 permsX6 memC6 nodesC6 = true := by
  decide +kernel

theorem extractC6_ok : extract6.1 = true ∧ nodesX6.length = 16 := by
  decide +kernel

def termExtract6 :=
  let z := parsePerms 4 (bsAt6 2317)
  termLoopX candM6 headers6 entries6 CORE6 z.1 2 96
    300 [TravTask.node [] 0 coreCost6 coreForbid6] z.2 []

def rowsX6 : List (List ℕ × TW) := termExtract6.2.2
def termsX6 : List TW := termsFor (nodesC6.map Prod.fst) rowsX6

theorem termExtractC6_ok : termExtract6.1 = true := by
  decide +kernel

theorem termC6_ok : termOK CORE6 CAND6 (nodesC6.map Prod.fst) termsX6 = true := by
  decide +kernel

/-- End-to-end compact-proofcert bridge for core6. -/
theorem core6_v10_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE6 CAND6 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  e2e satC6_ok candX6_ok candcX6_ok permsX6_ok memC6_ok rootC6_ok termC6_ok
    H hsize hlinear hle5 hcost hsupp hcore

end E19V10E2EBridge6

#print axioms E19V10E2EBridge6.core6_v10_colorable
#print axioms E19V10E2EBridge6.satC6_ok
#print axioms E19V10E2EBridge6.termC6_ok
