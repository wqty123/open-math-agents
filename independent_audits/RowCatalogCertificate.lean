import E19m.CatalogStateListReflection
import E19m.SIBatchCertificateInterface
import Mathlib.Tactic

open Finset E19Atomic E19AtomicMask E19Sat
open E19CatalogStateListReflection
open E19ValidBiglineCostReflection

namespace E19RowCatalogCertificate

abbrev Fam := Finset (Finset (Fin 13))

/-- Certificate predicate induced by an explicit encoded catalog row list. -/
def RowCatalogCert (rows : List (List ℕ)) (R : Fam) : Prop :=
  ∃ bs ∈ rows, R = bs.toFinset.image (decode 13)

theorem hcertvalid_of_catalogStatesValidBits {rows : List (List ℕ)}
    (hvalid : catalogStatesValidBits rows = true) :
    ∀ R, RowCatalogCert rows R → E19WeightedDegreeDeletion.ValidFam R := by
  intro R hR
  rcases hR with ⟨bs,hbs,rfl⟩
  have hb := (catalogStatesValidBits_iff rows).mp hvalid bs hbs
  rw [← validBiglineCost_iff_validFam]
  exact hb.2

theorem rowCatalogCert_root_of_catalogHasRootBits {rows : List (List ℕ)}
    (hroot : catalogHasRootBits rows = true) :
    RowCatalogCert rows ∅ := by
  have hmem := (catalogHasRootBits_iff rows).mp hroot
  refine ⟨[],hmem,?_⟩
  simp

#print axioms hcertvalid_of_catalogStatesValidBits
#print axioms rowCatalogCert_root_of_catalogHasRootBits

end E19RowCatalogCertificate
