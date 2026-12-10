import Lowclique355RoundRobinCertificates
import Lowclique355IsomorphismCertificates

/-!
# Join between raw-generator isomorphism rows and canonical coloring rows

The isomorphism certificates and round-robin certificates are separate finite catalogs.  This
file kernel-checks that every canonical state occurring in an isomorphism row is present in the
canonical round-robin catalog, and turns that finite lookup into a semantic membership theorem.
-/

namespace Lowclique355GeneratorIsomorphismJoin

open Lowclique355RoundRobinCertificates
open Lowclique355IsomorphismCertificates

/-- Boolean lookup of a canonical mask vector in the 355-row round-robin catalog. -/
def canonicalPresentInRoundRobin (can : List Nat) : Bool :=
  lowclique355Rows.any fun r => r.2.1 == can

/-- Every canonical row target of the raw-generator isomorphism catalog is present in the
round-robin catalog. -/
def allIsoCanonicalPresent : Bool :=
  lowclique355IsoRows.all fun r => canonicalPresentInRoundRobin r.2.2

set_option maxHeartbeats 20000000 in
/-- Kernel-checkable cross-catalog join certificate. -/
theorem all_isoCanonicalPresent : allIsoCanonicalPresent = true := by
  decide +kernel

/-- Semantic form of the cross-catalog join: every isomorphism-row canonical target is the
block vector of some round-robin row. -/
theorem exists_roundrobin_row_of_mem_isoRows
    {wiso : Nat} {raw can : List Nat}
    (hmem : (wiso, raw, can) ∈ lowclique355IsoRows) :
    ∃ w packed : Nat, (w, can, packed) ∈ lowclique355Rows := by
  have hall := all_isoCanonicalPresent
  simp only [allIsoCanonicalPresent, List.all_eq_true] at hall
  have hpred : canonicalPresentInRoundRobin can = true := hall (wiso, raw, can) hmem
  simp only [canonicalPresentInRoundRobin, List.any_eq_true] at hpred
  obtain ⟨rr, hrr, hcan⟩ := hpred
  simp only [beq_iff_eq] at hcan
  rcases rr with ⟨w, blocks, packed⟩
  have hbc : blocks = can := hcan
  subst blocks
  exact ⟨w, packed, hrr⟩

#print axioms all_isoCanonicalPresent
#print axioms exists_roundrobin_row_of_mem_isoRows

end Lowclique355GeneratorIsomorphismJoin
