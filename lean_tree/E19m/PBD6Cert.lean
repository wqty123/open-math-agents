import E19m.PBD6Sat

open E19PBD6Data E19PBD6Sat E19AtomicMask

namespace E19PBD6Cert

theorem saturation_cert : satOK nodes edges perms = true := by
  decide +kernel

theorem perms_valid : perms.all (E19Atomic.permOK 6) = true := by
  decide +kernel

#print axioms saturation_cert
#print axioms perms_valid

end E19PBD6Cert
