import E19m.V10Core2SatBridge
import E19m.V10TermExtract

open E19BS E19V7Stream E19V7Parse E19V10Term E19V10TermExtract E19V10SatBridge2 E19V10Cert
open E19Sat E19E2E E19CandMask E19PackedStatic E19AtomicMask E19Atomic

set_option maxRecDepth 100000

namespace E19V10E2EBridge2

/-- Extract terminal witnesses directly from the compact v10 terminal stream.
As with saturation, extraction is untrusted; the semantic `termOK` checker rechecks
every row against the proved modular-coloring checker. -/
def termExtract2 :=
  let z := parsePerms 29 (bsAt2 13804)
  termLoopX candM2 headers2 entries2 CORE2 z.1 5 240
    1000 [TravTask.node [] 0 coreCost2 coreForbid2] z.2 []

def rowsX2 : List (List ℕ × TW) := termExtract2.2.2
def termsX2 : List TW := termsFor (nodesC2.map Prod.fst) rowsX2

theorem termExtractX2_ok : termExtract2.1 = true ∧ termExtract2.2.1.pos = 15824 := by
  decide +kernel

/-- Semantic validation of compact-v10-extracted core2 terminal witnesses, aligned
with the key-sorted semantic node catalog. -/
theorem termX2_ok : termOK CORE2 CAND2 (nodesC2.map Prod.fst) termsX2 = true := by
  decide +kernel

/-- First end-to-end compact-proofcert bridge: every large family containing a
relabeled copy of core2 is properly 13-colorable.  Unlike the older explicit-data
theorem, both saturation and terminal witnesses here are extracted from the compact
v10 bitstream and then semantically rechecked. -/
theorem core2_v10_colorable (H : Finset (Finset (Fin 13))) (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : 12 ≤ ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13, img σ (stateOf CORE2 CAND2 []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    ∃ c : H → Fin 13, ∀ A B : H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B :=
  e2e satC2_ok candX2_ok candcX2_ok permsX2_ok memC2_ok rootC2_ok termX2_ok
    H hsize hlinear hle5 hcost hsupp hcore

end E19V10E2EBridge2

#print axioms E19V10E2EBridge2.core2_v10_colorable
#print axioms E19V10E2EBridge2.termX2_ok
