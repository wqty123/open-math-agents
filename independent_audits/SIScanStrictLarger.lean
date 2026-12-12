import E19m.SIScanInsertionBridge

/-!
Semantic simplification for strictly larger scan candidates.

When every existing line is strictly smaller than the candidate, the scan's
`SizeDominates` premise follows immediately and `TiedPass` is vacuous because its
equal-size hypothesis can never hold.  Thus production scan certificates for strict
larger candidates only need freshness and legality evidence; the intersection-count
maximum/argmax arithmetic is specific to equal-size candidates.
-/

namespace E19SIScanInsertionBridge

open SizeInterMaximality

theorem tiedPass_of_forall_card_lt {V : Type} [DecidableEq V]
    {F : Finset (Finset V)} {x : Finset V}
    (hlt : ∀ m ∈ F, m.card < x.card) :
    TiedPass F x := by
  intro m hm heq
  have hltm := hlt m hm
  rw [heq] at hltm
  exact False.elim (Nat.lt_irrefl _ hltm)

theorem sizeDominates_of_forall_card_lt {V : Type} [DecidableEq V]
    {F : Finset (Finset V)} {x : Finset V}
    (hlt : ∀ m ∈ F, m.card < x.card) :
    SizeDominates F x := by
  intro m hm
  exact Nat.le_of_lt (hlt m hm)

theorem scanInsertionOK_of_fresh_legal_forall_card_lt {R : Fam} {x : Finset (Fin 13)}
    (hnot : x ∉ R) (hlegal : E19Sat.Legal R x)
    (hlt : ∀ m ∈ R, m.card < x.card) :
    SIScanInsertionOK R x :=
  ⟨hnot, hlegal, sizeDominates_of_forall_card_lt hlt, tiedPass_of_forall_card_lt hlt⟩

#print axioms scanInsertionOK_of_fresh_legal_forall_card_lt
#print axioms tiedPass_of_forall_card_lt
#print axioms sizeDominates_of_forall_card_lt

end E19SIScanInsertionBridge
