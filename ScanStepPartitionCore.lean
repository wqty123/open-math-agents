import E19m.ReferenceCertCore

/-!
Lightweight two-dimensional scan-step partition algebra for reduction DAGs.

Partitions depend on both the parent family and the candidate line.  They can therefore
express parent chunks, candidate masks, dynamic edge-count packing, permutation clusters,
and tied/strict scan cases.  Overlap is allowed: shared DAG lemmas may satisfy several
partition obligations without being copied.
-/

namespace E19ScanStepPartitionCore

open E19SIScanStepInterface

/-- Orbit coverage for accepted scan insertions in a parent/candidate partition. -/
def ScanStepOn2 (Certified : Fam → Prop) (Accepted : Fam → Finset (Fin 13) → Prop)
    (part : Fam → Finset (Fin 13) → Prop) : Prop :=
  ∀ R x, Certified R → part R x → Accepted R x → CertOrbitStream Certified (insert x R)

/-- Combine a finite covering family of parent/candidate partitions. -/
theorem scanStep_all_of_partition2 (Certified : Fam → Prop)
    (Accepted : Fam → Finset (Fin 13) → Prop) (parts : List (Fam → Finset (Fin 13) → Prop))
    (hcover : ∀ R x, Certified R → Accepted R x → ∃ P, P ∈ parts ∧ P R x)
    (hleaves : ∀ P, P ∈ parts → ScanStepOn2 Certified Accepted P) :
    ∀ R x, Certified R → Accepted R x → CertOrbitStream Certified (insert x R) := by
  intro R x hcert hacc
  obtain ⟨P, hparts, hp⟩ := hcover R x hcert hacc
  exact hleaves P hparts R x hcert hp hacc

/-- Binary OMA reduction-node form. -/
theorem scanStep_all_of_binary2 (Certified : Fam → Prop)
    (Accepted : Fam → Finset (Fin 13) → Prop) (p q : Fam → Finset (Fin 13) → Prop)
    (hcover : ∀ R x, Certified R → Accepted R x → p R x ∨ q R x)
    (hp : ScanStepOn2 Certified Accepted p)
    (hq : ScanStepOn2 Certified Accepted q) :
    ∀ R x, Certified R → Accepted R x → CertOrbitStream Certified (insert x R) := by
  intro R x hcert hacc
  rcases hcover R x hcert hacc with h | h
  · exact hp R x hcert h hacc
  · exact hq R x hcert h hacc

/-- Quaternary OMA reduction-node form. -/
theorem scanStep_all_of_quaternary2 (Certified : Fam → Prop)
    (Accepted : Fam → Finset (Fin 13) → Prop) (p q r s : Fam → Finset (Fin 13) → Prop)
    (hcover : ∀ R x, Certified R → Accepted R x → p R x ∨ q R x ∨ r R x ∨ s R x)
    (hp : ScanStepOn2 Certified Accepted p)
    (hq : ScanStepOn2 Certified Accepted q)
    (hr : ScanStepOn2 Certified Accepted r)
    (hs : ScanStepOn2 Certified Accepted s) :
    ∀ R x, Certified R → Accepted R x → CertOrbitStream Certified (insert x R) := by
  intro R x hcert hacc
  rcases hcover R x hcert hacc with h | h | h | h
  · exact hp R x hcert h hacc
  · exact hq R x hcert h hacc
  · exact hr R x hcert h hacc
  · exact hs R x hcert h hacc

/-- Parent-only partitions are a special case of the two-dimensional form. -/
theorem scanStepOn2_of_parent_part {Certified : Fam → Prop}
    {Accepted : Fam → Finset (Fin 13) → Prop} {parentPart : Fam → Prop}
    (h : ∀ R x, Certified R → parentPart R → Accepted R x →
      CertOrbitStream Certified (insert x R)) :
    ScanStepOn2 Certified Accepted (fun R _x => parentPart R) := by
  intro R x hcert hp hacc
  exact h R x hcert hp hacc

#print axioms scanStep_all_of_binary2
#print axioms scanStep_all_of_quaternary2

end E19ScanStepPartitionCore
