import E19m.CliqueCoreAnchorAdapter
import E19m.AnchorCertificateDispatcher

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
Certified highclique exact-support coloring theorem, obtained by instantiating the
core-transport adapter with all 15 anchored exact-support certificates.
-/

open Finset E19Sat E19TerminalColoringBridge E19CliqueCoreRepresentatives

namespace E19HighcliqueAnchorCertificate

theorem clique_core_colorable_certified
    (L C : Finset (Finset (Fin 13))) (T : ℕ) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcovercost : ∑ a ∈ L.filter (fun b => 3 ≤ b.card),
      (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty)
    (hsize2 : ∀ A ∈ L, 2 ≤ A.card)
    (hlinear : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).card ≤ 1) :
    CoverProperColoring L := by
  exact clique_core_colorable_of_exact_support_and_anchor_certs
    L C T hC hsub hsize hcovercost hsupport hT12 hlinC hpairC hsize2 hlinear
    (fun ci H h2 hl hle5 hcost hsupp hcore =>
      E19AnchorCertificateDispatcher.anchored_certificate_universal
        ci T hT12 H h2 hl hle5 hcost hsupp hcore)

#print axioms clique_core_colorable_certified

end E19HighcliqueAnchorCertificate
