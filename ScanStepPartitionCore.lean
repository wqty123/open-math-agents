import E19m.ReferenceCertCore

/-!
Lightweight scan-step partition algebra for reduction DAGs.

The acceptance predicate is abstract here.  Upper semantic nodes can instantiate it with
scan maximality/completability, while leaves only prove orbit coverage on their assigned
parent/candidate partition.
-/

namespace E19ScanStepPartitionCore

open E19SIScanStepInterface

/-- Orbit coverage for accepted scan insertions, restricted to parent states in `part`. -/
def ScanStepOn (Certified : Fam → Prop) (Accepted : Fam → Finset (Fin 13) → Prop)
    (part : Fam → Prop) : Prop :=
  ∀ R x, Certified R → part R → Accepted R x → CertOrbitStream Certified (insert x R)

/-- Combine all partition leaves into an unrestricted scan-step premise. -/
theorem scanStep_all_of_partition (Certified : Fam → Prop)
    (Accepted : Fam → Finset (Fin 13) → Prop) (parts : List (Fam → Prop))
    (hcover : ∀ R, Certified R → ∃ P, P ∈ parts ∧ P R)
    (hleaves : ∀ P, P ∈ parts → ScanStepOn Certified Accepted P) :
    ∀ R x, Certified R → Accepted R x → CertOrbitStream Certified (insert x R) := by
  intro R x hcert hacc
  obtain ⟨P, hparts, hp⟩ := hcover R hcert
  exact hleaves P hparts R x hcert hp hacc

/-- Binary OMA reduction-node form. -/
theorem scanStep_all_of_binary (Certified : Fam → Prop)
    (Accepted : Fam → Finset (Fin 13) → Prop) (p q : Fam → Prop)
    (hcover : ∀ R, Certified R → p R ∨ q R)
    (hp : ScanStepOn Certified Accepted p)
    (hq : ScanStepOn Certified Accepted q) :
    ∀ R x, Certified R → Accepted R x → CertOrbitStream Certified (insert x R) := by
  intro R x hcert hacc
  rcases hcover R hcert with h | h
  · exact hp R x hcert h hacc
  · exact hq R x hcert h hacc

/-- Quaternary OMA reduction-node form. -/
theorem scanStep_all_of_quaternary (Certified : Fam → Prop)
    (Accepted : Fam → Finset (Fin 13) → Prop) (p q r s : Fam → Prop)
    (hcover : ∀ R, Certified R → p R ∨ q R ∨ r R ∨ s R)
    (hp : ScanStepOn Certified Accepted p)
    (hq : ScanStepOn Certified Accepted q)
    (hr : ScanStepOn Certified Accepted r)
    (hs : ScanStepOn Certified Accepted s) :
    ∀ R x, Certified R → Accepted R x → CertOrbitStream Certified (insert x R) := by
  intro R x hcert hacc
  rcases hcover R hcert with h | h | h | h
  · exact hp R x hcert h hacc
  · exact hq R x hcert h hacc
  · exact hr R x hcert h hacc
  · exact hs R x hcert h hacc

#print axioms scanStep_all_of_binary
#print axioms scanStep_all_of_quaternary

end E19ScanStepPartitionCore
