import E19m.IncidencePerm
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic

/-!
Computable finite checker for incidence-population equality.
-/

instance finsetFin6Fintype : Fintype (Finset (Fin 6)) where
  elems := (Finset.univ : Finset (Fin 6)).powerset
  complete q := by simp [Finset.mem_powerset]

namespace E19IncidenceCompute

open Finset
open E19IncidencePerm

/-- Computable incidence signature; propositionally identical to `incSet`, but avoids
using classical decidability in kernel evaluation. -/
def incSetC (A : Fin 6 → Finset (Fin 13)) (z : Fin 13) : Finset (Fin 6) :=
  (Finset.univ : Finset (Fin 6)).filter fun i => z ∈ A i

lemma incSetC_eq_incSet (A : Fin 6 → Finset (Fin 13)) (z : Fin 13) :
    incSetC A z = incSet A z := rfl

/-- Number of vertices having incidence type `q`. -/
def typeCount (A : Fin 6 → Finset (Fin 13)) (q : Finset (Fin 6)) : ℕ :=
  ((Finset.univ : Finset (Fin 13)).filter fun z => incSetC A z = q).card

lemma typeCount_eq_card (A : Fin 6 → Finset (Fin 13)) (q : Finset (Fin 6)) :
    typeCount A q = Fintype.card (typedVertices A q) := by
  have hp : (fun z : Fin 13 => incSetC A z = q) = (fun z : Fin 13 => incSet A z = q) := by
    funext z
    rw [incSetC_eq_incSet]
  let e : {z : Fin 13 // incSetC A z = q} ≃ typedVertices A q :=
    Equiv.subtypeEquivProp hp
  have hc := Fintype.card_congr e
  have hsub : Fintype.card {z : Fin 13 // incSetC A z = q} = typeCount A q := by
    rw [typeCount]
    exact Fintype.card_subtype _
  exact hsub.symm.trans hc

/-- Finite Boolean checker for all 64 incidence-type populations. -/
def incCountsOK (rep inp : Fin 6 → Finset (Fin 13)) : Bool :=
  decide (∀ q : Finset (Fin 6), typeCount rep q = typeCount inp q)

theorem incCountsOK_sound {rep inp : Fin 6 → Finset (Fin 13)}
    (h : incCountsOK rep inp = true) :
    ∀ q : Finset (Fin 6),
      Fintype.card (typedVertices rep q) = Fintype.card (typedVertices inp q) := by
  intro q
  have hc : typeCount rep q = typeCount inp q := of_decide_eq_true h q
  rw [typeCount_eq_card, typeCount_eq_card] at hc
  exact hc

/-- Computational transport interface consumed from the classification/padding tables. -/
theorem exists_perm_transport_blocks_of_incCountsOK
    (rep inp : Fin 6 → Finset (Fin 13))
    (h : incCountsOK rep inp = true) :
    ∃ σ : Fin 13 ≃ Fin 13, ∀ i : Fin 6,
      (rep i).map σ.toEmbedding = inp i :=
  exists_perm_transport_blocks rep inp (incCountsOK_sound h)

/-- Family-level computational transport interface. -/
theorem exists_perm_transport_family_of_incCountsOK
    (rep inp : Fin 6 → Finset (Fin 13))
    (h : incCountsOK rep inp = true) :
    ∃ σ : Fin 13 ≃ Fin 13,
      ((Finset.univ : Finset (Fin 6)).image rep).image (Finset.map σ.toEmbedding) =
        (Finset.univ : Finset (Fin 6)).image inp :=
  exists_perm_transport_family rep inp (incCountsOK_sound h)


end E19IncidenceCompute

#print axioms E19IncidenceCompute.exists_perm_transport_blocks_of_incCountsOK
#print axioms E19IncidenceCompute.exists_perm_transport_family_of_incCountsOK
