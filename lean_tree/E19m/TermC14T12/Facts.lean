import E19m.TermC14T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC14T12

theorem candTableOK : (List.range candCount).all (fun a => decide (candAt a = candL.getD a 0)) = true := by
  decide +kernel
#print axioms E19TermC14T12.candTableOK

theorem nodeIndicesBounded : (List.range nodeCount).all (fun i => (extOfNode i).all fun a => decide (a < candCount)) = true := by
  decide +kernel
#print axioms E19TermC14T12.nodeIndicesBounded

theorem ext_catalog_eq : (List.range nodeCount).map extOfNode = nodesList := by
  decide +kernel
#print axioms E19TermC14T12.ext_catalog_eq

end E19TermC14T12
