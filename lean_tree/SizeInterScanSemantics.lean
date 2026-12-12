import BiglineFamilyBasic
import SizeInterMaximality

namespace SizeInterScanSemantics

variable {V : Type} [DecidableEq V]
open BiglineFamilyBasic SizeInterMaximality

/-- Exact semantic condition evaluated by the DVFECSI01 scan for a candidate insertion:
candidate size in range, absence from the parent, pair-conflict legality, remaining cost,
and size/intersection maximality.  The concrete kernel circuit may compute these facts in
any equivalent way; this definition is the semantic contract it must reflect. -/
structure ScanInsertionOK (Fset : Finset (Finset V)) (x : Finset V) : Prop where
  notMem : x ∉ Fset
  sizeOk : 3 ≤ x.card ∧ x.card ≤ 5
  pairLegal : ∀ m ∈ Fset, (x ∩ m).card ≤ 1
  costOk : lineCost x + familyCost Fset ≤ 23
  sizeMax : SizeDominates Fset x
  tiedPass : TiedPass Fset x

/-- The scan predicate is strong enough to prove both required insertion-side facts:
the child remains a valid big-line family and the inserted line is size/intersection
maximal in that child. -/
theorem valid_and_maximal_of_scanInsertionOK
    {Fset : Finset (Finset V)} {x : Finset V}
    (hparent : ValidBigline Fset) (h : ScanInsertionOK Fset x) :
    ValidBigline (insert x Fset) ∧ MaximalSI (insert x Fset) x := by
  constructor
  · exact validBigline_insert Fset x h.notMem h.sizeOk hparent h.pairLegal h.costOk
  · exact (pass_iff_maximalSI_insert Fset x h.notMem).mp ⟨h.sizeMax, h.tiedPass⟩

/-- Conversely, every valid maximal insertion would be discovered by the scan predicate.
Thus the reflected bitplane certificate does not depend on a weaker or stronger filter. -/
theorem scanInsertionOK_of_valid_and_maximal
    {Fset : Finset (Finset V)} {x : Finset V}
    (hparent : ValidBigline Fset) (hxnot : x ∉ Fset)
    (hvalid : ValidBigline (insert x Fset))
    (hmax : MaximalSI (insert x Fset) x) :
    ScanInsertionOK Fset x := by
  rcases hvalid with ⟨hsz, hlin, hcostins⟩
  have hxsize : 3 ≤ x.card ∧ x.card ≤ 5 :=
    hsz x (Finset.mem_insert_self x Fset)
  have hpair : ∀ m ∈ Fset, (x ∩ m).card ≤ 1 := by
    intro m hm
    have hne : x ≠ m := by
      intro h
      subst h
      exact hxnot hm
    exact hlin x (Finset.mem_insert_self x Fset) m (Finset.mem_insert_of_mem hm) hne
  have hcost : lineCost x + familyCost Fset ≤ 23 := by
    rwa [familyCost_insert Fset x hxnot] at hcostins
  have hpass : SizeDominates Fset x ∧ TiedPass Fset x :=
    (pass_iff_maximalSI_insert Fset x hxnot).mpr hmax
  exact ⟨hxnot, hxsize, hpair, hcost, hpass.1, hpass.2⟩

theorem scanInsertionOK_iff_valid_and_maximal
    {Fset : Finset (Finset V)} {x : Finset V}
    (hparent : ValidBigline Fset) (hxnot : x ∉ Fset) :
    ScanInsertionOK Fset x ↔
      ValidBigline (insert x Fset) ∧ MaximalSI (insert x Fset) x := by
  constructor
  · exact valid_and_maximal_of_scanInsertionOK hparent
  · rintro ⟨hv, hm⟩
    exact scanInsertionOK_of_valid_and_maximal hparent hxnot hv hm

/-- Candidates strictly larger than every existing line have no tied-size comparisons at
all, so the arithmetic pass is vacuous once the non-arithmetic scan facts are known. -/
theorem scanInsertionOK_of_no_tied
    {Fset : Finset (Finset V)} {x : Finset V}
    (hxnot : x ∉ Fset)
    (hsizeOk : 3 ≤ x.card ∧ x.card ≤ 5)
    (hpairLegal : ∀ m ∈ Fset, (x ∩ m).card ≤ 1)
    (hcostOk : lineCost x + familyCost Fset ≤ 23)
    (hsizeMax : SizeDominates Fset x)
    (hnoTied : ∀ m ∈ Fset, m.card ≠ x.card) :
    ScanInsertionOK Fset x := by
  exact {
    notMem := hxnot
    sizeOk := hsizeOk
    pairLegal := hpairLegal
    costOk := hcostOk
    sizeMax := hsizeMax
    tiedPass := by
      intro m hm hcard
      exact False.elim (hnoTied m hm hcard)
  }

#print axioms scanInsertionOK_of_no_tied

theorem lineCost_ge_two_of_size_range {V : Type} [DecidableEq V] (x : Finset V)
    (h3 : 3 ≤ x.card) (h5 : x.card ≤ 5) : 2 ≤ lineCost x := by
  have hc : x.card = 3 ∨ x.card = 4 ∨ x.card = 5 := by omega
  rcases hc with h | h | h <;> simp only [lineCost] <;> rw [h] <;> omega

/-- Cost-22/23 families are terminal for the scan: every legal insertion costs at
least 2, so no semantic scan insertion can remain within the cap 23. -/
theorem not_scanInsertionOK_of_familyCost_ge22
    {V : Type} [DecidableEq V] {Fset : Finset (Finset V)} {x : Finset V}
    (hcostF : 22 ≤ familyCost Fset) :
    ¬ ScanInsertionOK Fset x := by
  intro h
  have hx := lineCost_ge_two_of_size_range x h.sizeOk.1 h.sizeOk.2
  have hle := h.costOk
  omega

#print axioms not_scanInsertionOK_of_familyCost_ge22

#print axioms scanInsertionOK_iff_valid_and_maximal

#print axioms valid_and_maximal_of_scanInsertionOK

end SizeInterScanSemantics
