import E19m.V10TableCheck
import E19m.Core7Sat
import E19m.PackedStatic7

open E19V10TableCheck E19PackedStatic

namespace E19V10Tables

theorem cand7_tables_ok : checkCandTables candM7 candV7 CAND7 = true := by
  decide +kernel

theorem inv7_table_ok : checkSortedInv candM7 candT7 96 = true := by
  decide +kernel

theorem ftab7_ok : checkFtab candM7 ftabM7 ftabWidth7 96 = true := by
  decide +kernel

theorem core7_statics_ok : checkCoreStatics candM7 coreMasks7 96 coreCost7 coreForbid7 = true := by
  decide +kernel

theorem pairtable7_ok : checkPairTable candV7 pairT7 ftabM7 ftabWidth7 candLen7 = true := by
  decide +kernel

theorem legalmasks7_ok : checkLegalityMasks candM7 96 allMask7 m3Mask7 m4Mask7 m5Mask7 = true := by
  decide +kernel

end E19V10Tables

#print axioms E19V10Tables.cand7_tables_ok
#print axioms E19V10Tables.inv7_table_ok
#print axioms E19V10Tables.ftab7_ok
#print axioms E19V10Tables.core7_statics_ok
#print axioms E19V10Tables.pairtable7_ok
#print axioms E19V10Tables.legalmasks7_ok
