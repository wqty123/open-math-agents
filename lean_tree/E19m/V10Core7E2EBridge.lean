import E19m.V10Core7SatBridge
import E19m.V10TermExtract

open E19BS E19V7Stream E19V7Parse E19V10Term E19V10TermExtract E19V10SatBridge7 E19V10Cert
open E19Sat E19E2E E19CandMask E19PackedStatic E19AtomicMask E19Atomic

set_option maxRecDepth 100000

namespace E19V10E2EBridge7

/-- Extract terminal witnesses directly from the compact v10 terminal stream.
As with saturation, extraction is untrusted; the semantic `termOK` checker rechecks
every row against the proved modular-coloring checker. -/
def termExtract7 :=
  let z := parsePerms 4 (bsAt7 1196)
  termLoopX candM7 headers7 entries7 CORE7 z.1 2 96
    300 [TravTask.node [] 0 coreCost7 coreForbid7] z.2 []

def rowsX7 : List (List ℕ × TW) := termExtract7.2.2
def termsX7 : List TW := termsFor (nodesC7.map Prod.fst) rowsX7

theorem termExtractX7_ok : termExtract7.1 = true ∧ termExtract7.2.1.pos = 1360 := by
  decide +kernel

/-- Semantic validation of compact-v10-extracted core7 terminal witnesses, aligned
with the key-sorted semantic node catalog. -/
theorem termX7_ok : termOK CORE7 CAND7 (nodesC7.map Prod.fst) termsX7 = true := by
  decide +kernel

/-- First end-to-end compact-proofcert bridge: every large family containing a
relabeled copy of core7 is properly 13-colorable.  Unlike the older explicit-data
theorem, both saturation and terminal witnesses here are extracted from the compact
v10 bitstream and then semantically rechecked. -/
theorem core7_v10_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE7 CAND7 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  e2e satC7_ok candX7_ok candcX7_ok permsX7_ok memC7_ok rootC7_ok termX7_ok
    H hsize hlinear hle5 hcost hsupp hcore

end E19V10E2EBridge7

#print axioms E19V10E2EBridge7.core7_v10_colorable
#print axioms E19V10E2EBridge7.termX7_ok
