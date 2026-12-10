import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
Interface skeleton for the connected order-11 exact-critical complement branch.

This file is deliberately only an interface/checkpoint.  It records that current Mathlib already
contains Tutte's theorem and a usable perfect-matching API.  The missing mathematical input is the
critical-cover argument that every relevant vertex-deleted complement has no Tutte violator.
-/

namespace SimpleGraph

variable {V : Type*} [Finite V] [DecidableEq V]

/-- A graph is factor-critical when deleting any vertex leaves a perfect matching. -/
def IsFactorCritical (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ M : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Subgraph, M.IsPerfectMatching

/-- Tutte reformulation of one deletion step in factor-criticality. -/
omit [DecidableEq V] in
theorem exists_perfectMatching_deleted_iff_no_tutte_violator
    (G : SimpleGraph V) (v : V) :
    (∃ M : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Subgraph, M.IsPerfectMatching) ↔
      ∀ u, ¬ ((⊤ : G.Subgraph).deleteVerts {v}).coe.IsTutteViolator u := by
  exact SimpleGraph.tutte

end SimpleGraph
