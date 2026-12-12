import E19m.SIExactKey
import E19m.SizeInterMaximality

open Finset E19Atomic E19AtomicMask E19Sat
open E19InvariantSignatureDeletion SizeInterMaximality

namespace E19SIMaximalEquivalence

abbrev Fam := Finset (Finset (Fin 13))

theorem interCount_eq_icnt (H : Fam) (x : Finset (Fin 13)) :
    SizeInterMaximality.interCount H x = E19SIExactKey.icnt H x := by
  unfold SizeInterMaximality.interCount E19SIExactKey.icnt SizeInterMaximality.Intersects
  rfl

/-- Exact bridge between the concrete size/intersection scan maximality predicate and
the lexicographic `sikey` maximality used by the older final-reduction interface. -/
theorem maximalSI_iff_sigmax_sikey (H : Fam) (x : Finset (Fin 13)) :
    SizeInterMaximality.MaximalSI H x ↔
      x ∈ H ∧ E19InvariantSignatureDeletion.SigMax E19SIExactKey.sikey H x := by
  constructor
  · rintro ⟨hxH, hsz, hcnt⟩
    refine ⟨hxH, ?_⟩
    intro u hu
    unfold E19SIExactKey.sikey
    rw [Prod.Lex.toLex_le_toLex]
    have hule : u.card ≤ x.card := hsz u hu
    by_cases heq : u.card = x.card
    · right
      refine ⟨heq, ?_⟩
      rw [← interCount_eq_icnt H u, ← interCount_eq_icnt H x]
      exact hcnt u hu heq
    · left
      omega
  · rintro ⟨hxH, hmax⟩
    refine ⟨hxH, ?_, ?_⟩
    · intro u hu
      have hle := hmax u hu
      unfold E19SIExactKey.sikey at hle
      rw [Prod.Lex.toLex_le_toLex] at hle
      rcases hle with hlt | ⟨heq, _⟩
      · omega
      · omega
    · intro u hu heq
      have hle := hmax u hu
      unfold E19SIExactKey.sikey at hle
      rw [Prod.Lex.toLex_le_toLex] at hle
      rw [interCount_eq_icnt H u, interCount_eq_icnt H x]
      rcases hle with hlt | ⟨_,hcnt⟩
      · omega
      · exact hcnt

/-- Inserted-line form exactly matching the scan step: scan maximality implies the
`SigGood` decomposition used by the exact-key reachability theorem. -/
theorem sigGood_sikey_of_insert_legal_maximal {W : Fam} {x : Finset (Fin 13)}
    (hlegal : E19Sat.Legal W x) (hmax : SizeInterMaximality.MaximalSI (insert x W) x) :
    E19InvariantSignatureDeletion.SigGood E19SIExactKey.sikey W x := by
  refine ⟨hlegal, ?_⟩
  exact ((maximalSI_iff_sigmax_sikey (insert x W) x).mp hmax).2

#print axioms interCount_eq_icnt
#print axioms maximalSI_iff_sigmax_sikey
#print axioms sigGood_sikey_of_insert_legal_maximal

end E19SIMaximalEquivalence
