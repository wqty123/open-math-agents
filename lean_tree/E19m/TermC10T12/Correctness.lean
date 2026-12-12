import E19m.TermC10T12.Facts
import E19m.TermC10T12.Final

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC10T12
open E19PackedTerminal E19Sat E19E2E E19TerminalColoringBridge

theorem candNodeOK : (List.range nodeCount).all (fun j => (extOfNode j).all (fun a => decide (candAt a = candL.getD a 0))) = true := by
  decide +kernel

theorem candAt_correct {j a : Nat} (hj : j ∈ List.range nodeCount) (ha : a ∈ extOfNode j) :
    candAt a = candL.getD a 0 := by
  have h1 := List.all_eq_true.mp candNodeOK j hj
  have h2 := List.all_eq_true.mp h1 a ha
  simpa using h2

theorem terminal_certificate_node {j : Nat} (hj : j ∈ List.range nodeCount)
    (hexact : popc (supBits (core ++ (extOfNode j).map candAt)) = target) :
    TerminalCertificateColoring (stateOf core candL (extOfNode j)) := by
  have hrow := scanTerminalListT1_sound scanFull hj hexact
  exact terminal_row_certificate_t1 hexact hrow (fun a ha => candAt_correct hj ha)

theorem node_index_of_mem {t : List Nat} (ht : t ∈ nodesList) :
    ∃ j, j ∈ List.range nodeCount ∧ extOfNode j = t := by
  have hm : t ∈ (List.range nodeCount).map extOfNode := by
    rwa [ext_catalog_eq]
  rcases List.mem_map.mp hm with ⟨j, hj, hje⟩
  exact ⟨j, hj, hje⟩

#print axioms E19TermC10T12.terminal_certificate_node
#print axioms E19TermC10T12.node_index_of_mem

end E19TermC10T12
