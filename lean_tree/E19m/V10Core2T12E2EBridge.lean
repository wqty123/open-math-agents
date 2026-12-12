import E19m.V10ExtractTarget
import E19m.V10Data2T12
import E19m.PackedStatic2T12
import E19m.Core2Sat
import E19m.E2ETarget
import E19m.PackedTrieSound
import E19m.V10TermExtract

open E19BS E19V7Stream E19V7Parse E19V10ExtractTarget E19V10Extract E19V10TermExtract E19Sat E19SatTarget E19E2ETarget
open E19CandMask E19PackedStatic E19AtomicMask E19Atomic E19PackedTrieSound

set_option maxRecDepth 100000

namespace E19V10Core2T12E2E

def bsAt2t12 (pos : ℕ) : BS :=
  let q := pos / 2048
  let r := pos % 2048
  let st : BS := {buf:=0,bits:=0,pos:=q*2048,rest:=data10_2t12.drop q}
  (get st r).2

/-- Semantic permutation list: compact packed-nibble permutations recoded to the
proved positional representation, plus artificial identity for direct children. -/
def permsX : List ℕ :=
  ((List.range 33).map fun i => posOfPacked (bits permlib2t12 (i*52) 52)) ++ [identityPos13]

def extractSat :=
  travLoopXTarget candM2t12 candV2t12 pairT2t12 candT2t12 permlib2t12 headers2t12 entries2t12
    allMask2t12 m3Mask2t12 m4Mask2t12 m5Mask2t12 6 33 240 12
    500 [TravTaskTS.node [] 0 coreCost2t12 coreForbid2t12 coreSup2t12] (bsAt2t12 2924) []

def nodesX := extractSat.2.2

def lookupWits : List (List ℕ × List (ℕ × List ℕ)) → List ℕ → List (ℕ × List ℕ)
  | [], _ => []
  | (t,ws) :: ns, u => if t = u then ws else lookupWits ns u

def nodesC := (collectCatalog headers2t12 entries2t12).map fun t => (t, lookupWits nodesX t)
def memC (t : List ℕ) : Bool := memCat headers2t12 entries2t12 t

theorem extractSat_ok : extractSat.1 = true ∧ extractSat.2.1.pos = 6680 ∧ nodesX.length = 114 := by
  decide +kernel

theorem permsX_ok : permsX.all (permOK 13) = true := by
  decide +kernel

theorem candX_ok : CAND2 = candList CORE2 := rfl
theorem candcX_ok : CANDC2 = candCost CAND2 := rfl

theorem satT12_ok : satOKTarget 12 CORE2 CAND2 CANDC2 permsX memC nodesC = true := by
  decide +kernel


theorem map_fst_self_local {α β : Type*} (f : α → β) : ∀ xs : List α,
    ((xs.map fun x => (x, f x)).map Prod.fst) = xs
  | [] => rfl
  | x :: xs => by simp [map_fst_self_local f xs]

theorem memC_ok : ∀ t, memC t = true → ∃ ws, (t, ws) ∈ nodesC := by
  have catC_ok : collectCatalog headers2t12 entries2t12 = nodesC.map Prod.fst := by
    exact (map_fst_self_local (lookupWits nodesX) (collectCatalog headers2t12 entries2t12)).symm
  exact memCat_hmem catC_ok

theorem rootC_ok : memC [] = true := by
  decide +kernel

/-- Exact-target terminal extraction.  For target12 in the viability-pruned DAG,
support≥12 coincides with support exactly12. -/
def termExtract :=
  let z := parsePerms 29 (bsAt2t12 6736)
  termLoopX candM2t12 headers2t12 entries2t12 CORE2 z.1 5 240
    500 [TravTask.node [] 0 coreCost2t12 coreForbid2t12] z.2 []

def rowsX := termExtract.2.2
def termsX := termsFor (nodesC.map Prod.fst) rowsX

theorem termExtract_ok : termExtract.1 = true ∧ termExtract.2.1.pos = 8443 := by
  decide +kernel

theorem termT12_ok : termOKT 12 CORE2 CAND2 (nodesC.map Prod.fst) termsX = true := by
  decide +kernel

/-- First end-to-end exact-support-target compact certificate: every large family whose
exact-support12 large subfamily contains a relabeled core2 is properly 13-colorable. -/
theorem core2_t12_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card = 12)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE2 CAND2 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  e2e_target satT12_ok candX_ok candcX_ok permsX_ok memC_ok rootC_ok termT12_ok
    H hsize hlinear hle5 hcost hsupp hcore

end E19V10Core2T12E2E

#print axioms E19V10Core2T12E2E.core2_t12_colorable
