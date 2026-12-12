import E19m.V10Extract
import E19m.V10Data4
import E19m.Core4Sat
import E19m.PackedStatic4
import E19m.PackedTrieSound
import E19m.V10TermExtract

open E19BS E19V7Stream E19V7Parse E19V10Extract E19V10TermExtract E19Sat E19E2E E19CandMask E19PackedStatic E19AtomicMask E19Atomic E19PackedTrieSound

set_option maxRecDepth 100000

namespace E19V10E2EBridge4

def bsAt4 (pos : ℕ) : BS :=
  let q := pos / 2048
  let r := pos % 2048
  let st : BS := {buf:=0,bits:=0,pos:=q*2048,rest:=data10_4.drop q}
  (get st r).2

def permsX4 : List ℕ :=
  ((List.range 154).map fun i => posOfPacked (bits permlib4 (i*52) 52)) ++ [identityPos13]

def extract4 :=
  travLoopXP candM4 candV4 pairT4 candT4 permlib4 headers4 entries4
    allMask4 m3Mask4 m4Mask4 m5Mask4 8 154 245
    391 [TravTask.node [] 0 coreCost4 coreForbid4] (bsAt4 8993) []

def nodesX4 : List (List ℕ × List (ℕ × List ℕ)) := extract4.2.2

def lookupWits : List (List ℕ × List (ℕ × List ℕ)) → List ℕ → List (ℕ × List ℕ)
  | [], _ => []
  | (t,ws) :: ns, u => if t = u then ws else lookupWits ns u

def nodesC4 : List (List ℕ × List (ℕ × List ℕ)) :=
  (collectCatalog headers4 entries4).map fun t => (t, lookupWits nodesX4 t)

def memC4 (t : List ℕ) : Bool := memCat headers4 entries4 t

theorem map_fst_self {α β : Type*} (f : α → β) : ∀ xs : List α,
    ((xs.map fun x => (x, f x)).map Prod.fst) = xs
  | [] => rfl
  | x :: xs => by simp [map_fst_self f xs]

theorem catC4_ok : collectCatalog headers4 entries4 = nodesC4.map Prod.fst := by
  exact (map_fst_self (lookupWits nodesX4) (collectCatalog headers4 entries4)).symm

theorem memC4_ok : ∀ t, memC4 t = true → ∃ ws, (t, ws) ∈ nodesC4 :=
  memCat_hmem catC4_ok

theorem rootC4_ok : memC4 [] = true := by
  decide +kernel

theorem permsX4_ok : permsX4.all (permOK 13) = true := by
  decide +kernel

theorem candX4_ok : CAND4 = candList CORE4 := rfl
theorem candcX4_ok : CANDC4 = candCost CAND4 := rfl

theorem satC4_ok : satOK CORE4 CAND4 CANDC4 permsX4 memC4 nodesC4 = true := by
  decide +kernel

theorem extractC4_ok : extract4.1 = true ∧ nodesX4.length = 97 := by
  decide +kernel

def termExtract4 :=
  let z := parsePerms 19 (bsAt4 16025)
  termLoopX candM4 headers4 entries4 CORE4 z.1 5 245
    391 [TravTask.node [] 0 coreCost4 coreForbid4] z.2 []

def rowsX4 : List (List ℕ × TW) := termExtract4.2.2
def termsX4 : List TW := termsFor (nodesC4.map Prod.fst) rowsX4

theorem termExtractC4_ok : termExtract4.1 = true := by
  decide +kernel

theorem termC4_ok : termOK CORE4 CAND4 (nodesC4.map Prod.fst) termsX4 = true := by
  decide +kernel

/-- End-to-end compact-proofcert bridge for core4. -/
theorem core4_v10_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE4 CAND4 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  e2e satC4_ok candX4_ok candcX4_ok permsX4_ok memC4_ok rootC4_ok termC4_ok
    H hsize hlinear hle5 hcost hsupp hcore

end E19V10E2EBridge4

#print axioms E19V10E2EBridge4.core4_v10_colorable
#print axioms E19V10E2EBridge4.satC4_ok
#print axioms E19V10E2EBridge4.termC4_ok
