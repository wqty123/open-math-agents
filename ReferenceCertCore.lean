import E19m.MaskPermutationCore

namespace E19Sat

abbrev img (e : Fin 13 ≃ Fin 13) (W : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  W.image (Finset.map e.toEmbedding)

end E19Sat

namespace E19SIScanStepInterface

abbrev Fam := Finset (Finset (Fin 13))

/-- Stream-oriented certified-orbit witness: the certified child representative is the
forward permutation image of the labeled insertion. -/
def CertOrbitStream (Certified : Fam → Prop) (H : Fam) : Prop :=
  ∃ Q : Fam, Certified Q ∧ ∃ π : Fin 13 ≃ Fin 13, Q = E19Sat.img π H

end E19SIScanStepInterface
