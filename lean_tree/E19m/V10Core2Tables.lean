import E19m.V10TableCheck
import E19m.Core2Sat
import E19m.PackedStatic2

open E19V10TableCheck E19PackedStatic

namespace E19V10Tables

theorem cand2_tables_ok : checkCandTables candM2 candV2 CAND2 = true := by
  decide +kernel

theorem inv2_table_ok : checkSortedInv candM2 candT2 240 = true := by
  decide +kernel

theorem ftab2_ok : checkFtab candM2 ftabM2 ftabWidth2 240 = true := by
  decide +kernel

theorem core2_statics_ok : checkCoreStatics candM2 coreMasks2 240 coreCost2 coreForbid2 = true := by
  decide +kernel

theorem pairtable2_ok : checkPairTable candV2 pairT2 ftabM2 ftabWidth2 candLen2 = true := by
  decide +kernel

theorem legalmasks2_ok : checkLegalityMasks candM2 240 allMask2 m3Mask2 m4Mask2 m5Mask2 = true := by
  decide +kernel

end E19V10Tables

#print axioms E19V10Tables.cand2_tables_ok
#print axioms E19V10Tables.inv2_table_ok
#print axioms E19V10Tables.ftab2_ok
#print axioms E19V10Tables.core2_statics_ok
#print axioms E19V10Tables.pairtable2_ok
#print axioms E19V10Tables.legalmasks2_ok
