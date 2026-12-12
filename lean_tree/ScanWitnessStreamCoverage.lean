import Mathlib.Data.Fintype.Powerset
import WitnessCountCoverage
import CompletableScanCoverage

/-!
Witness-stream formulation of scan no-omission.

The bitplane scan certificates determine exactly which candidates pass.  Count-aligned
reference streams do not need to prove that fact again; they only need one valid orbit
witness for every passing candidate.  This file isolates that finite coverage argument.
-/

namespace ScanWitnessStreamCoverage

open SizeInterScanSemantics PermutationNoOmission WitnessCountCoverage
open scoped Classical

/-- All mathematically passing insertions into one parent family. -/
noncomputable def passingCandidates (R : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  Finset.univ.filter fun x => ScanInsertionOK R x

/-- Count-aligned witness streams are complete: if every witness candidate passes, the
witness candidates are distinct, their number equals the number of passing candidates,
and every witness carries an orbit proof, then every passing insertion is covered. -/
theorem certOrbit_of_countAlignedWitnessStream
    (Certified : Finset (Finset (Fin 13)) → Prop)
    (R : Finset (Finset (Fin 13)))
    {β : Type} [DecidableEq β]
    (ws : List β) (candOf : β → Finset (Fin 13))
    (horbit : ∀ w ∈ ws, CertOrbit Certified (insert (candOf w) R))
    (hsub : ∀ w ∈ ws, candOf w ∈ passingCandidates R)
    (hnd : (ws.map candOf).Nodup)
    (hcount : ws.length = (passingCandidates R).card) :
    ∀ x, ScanInsertionOK R x → CertOrbit Certified (insert x R) := by
  intro x hx
  have hxpass : x ∈ passingCandidates R := by
    unfold passingCandidates
    simp [hx]
  rcases mem_witness_of_count_aligned (passingCandidates R) ws candOf hsub hnd hcount x hxpass with ⟨w, hw, hwx⟩
  rw [← hwx]
  exact horbit w hw

#print axioms ScanWitnessStreamCoverage.certOrbit_of_countAlignedWitnessStream

end ScanWitnessStreamCoverage
