import E19m.CertC11T13.Final
import E19m.TermC11T13.Correctness
import E19m.TerminalEnumerationFromSat
import E19m.PackedTrieSound
import E19m.CliqueCoreAnchorAdapter

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19IntegratedC11T13

open Finset E19Sat E19E2E E19TerminalColoringBridge E19TerminalEnumerationFromSat
open E19PackedTerminal E19CliqueCoreRepresentatives

def ci15 : Fin 15 := ⟨11, by decide⟩

theorem core_eq : E19CertC11T13.CORE = coreMaskList ci15 := by
  decide +kernel

theorem rootstate_eq :
    stateOf E19CertC11T13.CORE E19CertC11T13.CAND [] =
      stateOf (coreMaskList ci15) [] [] := by
  simp [stateOf, blocksOf, core_eq]

theorem hcat_rows :
    E19PackedStatic.collectCatalog E19CertC11T13.HEADERS E19CertC11T13.ENTRIES =
      E19CertC11T13.rowsFull.map Prod.fst := by
  rw [E19CertC11T13.catalog_eq, ← E19CertC11T13.rows_catalog_eq]

theorem hmemCat (t : List ℕ) (h : E19CertC11T13.memC t = true) :
    ∃ ws, (t, ws) ∈ E19CertC11T13.rowsFull := by
  exact E19PackedTrieSound.memCat_hmem hcat_rows t h

theorem catalogComplete :
    CatalogTerminalComplete E19TermC11T13.target E19CertC11T13.CORE E19CertC11T13.CAND
      E19CertC11T13.memC :=
  catalogTerminalComplete_of_saturation E19CertC11T13.satFull E19CertC11T13.cand_eq
    E19CertC11T13.candc_eq E19CertC11T13.permsOK hmemCat E19CertC11T13.rootMem

theorem cert_coloring
    (H : Finset (Finset (Fin 13)))
    (hsize : ∀ A ∈ H, 2 ≤ A.card)
    (hlinear : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1)
    (hle5 : ∀ A ∈ H.filter (fun A => 3 ≤ A.card), A.card ≤ 5)
    (hcost : costF (H.filter (fun A => 3 ≤ A.card)) ≤ 23)
    (hsupp : ((H.filter (fun A => 3 ≤ A.card)).biUnion id).card = E19TermC11T13.target)
    (hcore : ∃ σ : Fin 13 ≃ Fin 13,
      img σ (stateOf (coreMaskList ci15) [] []) ⊆ H.filter (fun A => 3 ≤ A.card)) :
    CoverProperColoring H := by
  classical
  set Hl := H.filter (fun A => 3 ≤ A.card) with hHl
  have hsize35 : ∀ A ∈ Hl, 3 ≤ A.card ∧ A.card ≤ 5 := by
    intro A hA
    exact ⟨(mem_filter.mp hA).2, hle5 A (by simpa [hHl] using hA)⟩
  have hlinHl : ∀ A ∈ Hl, ∀ B ∈ Hl, A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A hA B hB hne
    exact hlinear A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne
  have hcostHl : costF Hl ≤ 23 := by
    simpa [hHl] using hcost
  have hsuppHl : (Hl.biUnion id).card = E19TermC11T13.target := by
    simpa [hHl] using hsupp
  have hcoreCat : ∃ σ : Fin 13 ≃ Fin 13,
      img σ (stateOf E19CertC11T13.CORE E19CertC11T13.CAND []) ⊆ Hl := by
    obtain ⟨σ, hσ⟩ := hcore
    refine ⟨σ, ?_⟩
    simpa [hHl, rootstate_eq] using hσ
  obtain ⟨t, ht, e, hte⟩ := catalogComplete Hl hsize35 hlinHl hcostHl hsuppHl hcoreCat
  obtain ⟨ws, hws⟩ := hmemCat t ht
  have htrow : t ∈ E19CertC11T13.rowsFull.map Prod.fst :=
    List.mem_map.mpr ⟨(t, ws), hws, rfl⟩
  rw [E19CertC11T13.rows_catalog_eq] at htrow
  obtain ⟨j, hj, hje⟩ := E19TermC11T13.node_index_of_mem htrow
  have hsuppop : popc (supBits (blocksOf E19CertC11T13.CORE E19CertC11T13.CAND t)) =
      E19TermC11T13.target := by
    have h1 : popc (supBits (blocksOf E19CertC11T13.CORE E19CertC11T13.CAND t)) =
        ((stateOf E19CertC11T13.CORE E19CertC11T13.CAND t).biUnion id).card := by
      rw [← card_decode, decode_supBits]
      rfl
    calc popc (supBits (blocksOf E19CertC11T13.CORE E19CertC11T13.CAND t))
        = ((stateOf E19CertC11T13.CORE E19CertC11T13.CAND t).biUnion id).card := h1
      _ = ((img e Hl).biUnion id).card := by rw [← hte]
      _ = (Hl.biUnion id).card := card_supp_img e Hl
      _ = E19TermC11T13.target := hsuppHl
  have hcandmem : ∀ a, a ∈ E19TermC11T13.extOfNode j →
      E19TermC11T13.candAt a = E19TermC11T13.candL.getD a 0 :=
    fun a ha => E19TermC11T13.candAt_correct hj ha
  have hblocks : E19TermC11T13.core ++ (E19TermC11T13.extOfNode j).map E19TermC11T13.candAt =
      blocksOf E19TermC11T13.core E19TermC11T13.candL (E19TermC11T13.extOfNode j) := by
    unfold blocksOf
    rw [map_candAt_eq_getD_of_mem hcandmem]
  have hexact : popc (supBits (E19TermC11T13.core ++
      (E19TermC11T13.extOfNode j).map E19TermC11T13.candAt)) = E19TermC11T13.target := by
    rw [hblocks, hje]
    exact hsuppop
  have hcertTerm := E19TermC11T13.terminal_certificate_node hj hexact
  have hcertState : TerminalCertificateColoring
      (stateOf E19CertC11T13.CORE E19CertC11T13.CAND t) := by
    rw [← hje]
    exact hcertTerm
  rw [hte] at hcertState
  have hcertHl : TerminalCertificateColoring Hl :=
    terminalCertificateColoring_of_image Hl e hcertState
  exact coverProperColoring_of_terminalCertificate H Hl hHl hsize hlinear hcertHl

#print axioms E19IntegratedC11T13.catalogComplete
#print axioms E19IntegratedC11T13.cert_coloring

end E19IntegratedC11T13
