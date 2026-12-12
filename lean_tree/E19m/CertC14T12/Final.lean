import E19m.SatTarget
import E19m.PackedTrieSound
import E19m.FastSatTarget
import E19m.CertC14T12.Chunk000
import E19m.CertC14T12.PermChunk000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19CertC14T12

def rowsFull : List (List Nat × List (Nat × List Nat)) :=
  rows000

theorem permCount_length : PERMCOUNT = PERMS.length := by
  simp [PERMS]

theorem permFast_correct (i : Nat) (hi : i < PERMS.length) :
    E19FastSatTarget.permFastAt PERMCHUNKS i = PERMS.getD i 0 := by
  have hl : PERMS.length = PERMCOUNT := by simp [PERMS]
  have hiN : i < PERMCOUNT := by rwa [hl] at hi
  unfold PERMS
  exact (E19FastSatTarget.getD_map_range_nat (E19FastSatTarget.permFastAt PERMCHUNKS) PERMCOUNT i hiN).symm

theorem satSlow000 : E19SatTarget.satOKTarget 12 CORE CAND CANDC PERMS memC rows000 = true :=
  E19FastSatTarget.satOKTargetFast_sound permCount_length permFast_correct sat000

theorem satRest000 : E19SatTarget.satOKTarget 12 CORE CAND CANDC PERMS memC rows000 = true := satSlow000

theorem satFull : E19SatTarget.satOKTarget 12 CORE CAND CANDC PERMS memC rowsFull = true := satRest000

theorem cand_eq : CAND = E19Sat.candList CORE := by
  decide +kernel
#print axioms E19CertC14T12.cand_eq

theorem candc_eq : CANDC = E19Sat.candCost CAND := by
  decide +kernel
#print axioms E19CertC14T12.candc_eq

def allPermInds : List Nat :=
  permInds000

theorem permOKRest000 : permInds000.all (fun i => E19Atomic.permOK 13 (E19FastSatTarget.permFastAt PERMCHUNKS i)) = true := permOKChunk000

theorem permInds_cover : allPermInds = List.range PERMCOUNT := by
  decide +kernel

theorem permOKAll : (List.range PERMCOUNT).all (fun i => E19Atomic.permOK 13 (E19FastSatTarget.permFastAt PERMCHUNKS i)) = true := by
  rw [← permInds_cover]
  exact permOKRest000

theorem permFastOK_pointwise (i : Nat) (hi : i < PERMCOUNT) :
    E19Atomic.permOK 13 (E19FastSatTarget.permFastAt PERMCHUNKS i) = true :=
  List.all_eq_true.mp permOKAll i (List.mem_range.mpr hi)

theorem permsOK : PERMS.all (E19Atomic.permOK 13) = true := by
  unfold PERMS
  exact E19FastSatTarget.all_map_range_of_pointwise (E19FastSatTarget.permFastAt PERMCHUNKS) (E19Atomic.permOK 13) PERMCOUNT permFastOK_pointwise
#print axioms E19CertC14T12.permsOK

theorem rootMem : memC [] = true := by
  decide +kernel
#print axioms E19CertC14T12.rootMem

theorem catalog_eq : E19PackedStatic.collectCatalog HEADERS ENTRIES = nodesList := by
  decide +kernel
#print axioms E19CertC14T12.catalog_eq

theorem rows_catalog_eq : rowsFull.map Prod.fst = nodesList := by
  decide +kernel
#print axioms E19CertC14T12.rows_catalog_eq

end E19CertC14T12
