import E19m.MaskPermutationCore
import E19m.Sat

namespace E19SIScanStepInterface

abbrev Fam := Finset (Finset (Fin 13))

/-- Stream-oriented certified-orbit witness: the certified child representative is the
forward permutation image of the labeled insertion. -/
def CertOrbitStream (Certified : Fam → Prop) (H : Fam) : Prop :=
  ∃ Q : Fam, Certified Q ∧ ∃ π : Fin 13 ≃ Fin 13, Q = E19Sat.img π H

end E19SIScanStepInterface
