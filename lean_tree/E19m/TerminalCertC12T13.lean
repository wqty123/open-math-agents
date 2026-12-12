import E19m.IntegratedC12T13

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! Terminal-only enumeration certificate for the exact canonical core/target pair C12T13.
The index type contains exactly the catalog nodes whose support is the target; every such
state carries a reflected terminal colouring, and saturation completeness covers every
feasible canonical-core extension up to vertex permutation. -/

namespace E19TerminalCertC12T13

open Finset E19Sat E19E2E E19TerminalColoringBridge E19TerminalEnumerationFromSat
open E19PackedTerminal E19CliqueCoreRepresentatives

def ExactTerminalNode (j : Nat) : Prop :=
  j ∈ List.range E19TermC12T13.nodeCount ∧
    popc (supBits (E19TermC12T13.core ++ (E19TermC12T13.extOfNode j).map E19TermC12T13.candAt)) = E19TermC12T13.target

def TerminalNode := {j : Nat // ExactTerminalNode j}

def terminalStates (j : TerminalNode) : Finset (Finset (Fin 13)) :=
  stateOf E19CertC12T13.CORE E19CertC12T13.CAND (E19TermC12T13.extOfNode j.1)

theorem terminal_certificate_state (j : TerminalNode) :
    TerminalCertificateColoring (terminalStates j) := by
  exact E19TermC12T13.terminal_certificate_node j.2.1 j.2.2

/-- Canonical terminal coverage up to permutation: every feasible exact-support family
containing the exact canonical core is represented by one certified terminal row. -/
theorem canonical_terminal_coverage_upToPerm
    (H : Fam)
    (hsize : ∀ A ∈ H, 3 ≤ A.card ∧ A.card ≤ 5)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hcost : costF H ≤ 23)
    (hsupp : (H.biUnion id).card = E19TermC12T13.target)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13,
      img σ (stateOf (coreMaskList E19IntegratedC12T13.ci15) [] []) ⊆ H) :
    ∃ j : TerminalNode, ∃ e : Fin 13 ≃ Fin 13,
      terminalStates j = img e H := by
  have hcoreCat : ∃ σ : Fin 13 ≃ Fin 13,
      img σ (stateOf E19CertC12T13.CORE E19CertC12T13.CAND []) ⊆ H := by
    obtain ⟨σ, hσ⟩ := hcore
    refine ⟨σ, ?_⟩
    simpa [E19IntegratedC12T13.rootstate_eq] using hσ
  obtain ⟨t, ht, e, hte⟩ := E19IntegratedC12T13.catalogComplete H hsize hlinear hcost hsupp hcoreCat
  obtain ⟨ws, hws⟩ := E19IntegratedC12T13.hmemCat t ht
  have htrow : t ∈ E19CertC12T13.rowsFull.map Prod.fst :=
    List.mem_map.mpr ⟨(t, ws), hws, rfl⟩
  rw [E19CertC12T13.rows_catalog_eq] at htrow
  obtain ⟨j, hj, hje⟩ := E19TermC12T13.node_index_of_mem htrow
  have hsuppop : popc (supBits (blocksOf E19CertC12T13.CORE E19CertC12T13.CAND t)) = E19TermC12T13.target := by
    have h1 : popc (supBits (blocksOf E19CertC12T13.CORE E19CertC12T13.CAND t)) =
        ((stateOf E19CertC12T13.CORE E19CertC12T13.CAND t).biUnion id).card := by
      rw [← card_decode, decode_supBits]
      rfl
    calc popc (supBits (blocksOf E19CertC12T13.CORE E19CertC12T13.CAND t))
        = ((stateOf E19CertC12T13.CORE E19CertC12T13.CAND t).biUnion id).card := h1
      _ = ((img e H).biUnion id).card := by rw [← hte]
      _ = (H.biUnion id).card := card_supp_img e H
      _ = E19TermC12T13.target := hsupp
  have hcandmem : ∀ a, a ∈ E19TermC12T13.extOfNode j →
      E19TermC12T13.candAt a = E19TermC12T13.candL.getD a 0 :=
    fun a ha => E19TermC12T13.candAt_correct hj ha
  have hblocks : E19TermC12T13.core ++ (E19TermC12T13.extOfNode j).map E19TermC12T13.candAt =
      blocksOf E19TermC12T13.core E19TermC12T13.candL (E19TermC12T13.extOfNode j) := by
    unfold blocksOf
    rw [map_candAt_eq_getD_of_mem hcandmem]
  have hexact : popc (supBits (E19TermC12T13.core ++
      (E19TermC12T13.extOfNode j).map E19TermC12T13.candAt)) = E19TermC12T13.target := by
    rw [hblocks, hje]
    exact hsuppop
  let jj : TerminalNode := ⟨j, hj, hexact⟩
  refine ⟨jj, e, ?_⟩
  change stateOf E19CertC12T13.CORE E19CertC12T13.CAND (E19TermC12T13.extOfNode j) = img e H
  rw [hje]
  exact hte

#print axioms E19TerminalCertC12T13.terminal_certificate_state
#print axioms E19TerminalCertC12T13.canonical_terminal_coverage_upToPerm

end E19TerminalCertC12T13
