import ParentSegmentProdAdapter11
import TerminalObjectColorReflection
import E19m.Mod

namespace ExpansionObjectBridge

open ParentSegmentProd TerminalObjectColor TerminalBP

/-- Fixed11 expanded rows have the exact 11×13 shape required by the direct
terminal validator, provided the candidate row itself has 13 vertex planes. -/
theorem expandedRows_shape11 (ps : List (Nat × Nat × List Nat)) (candrow : List Nat)
    (hps : ∀ p ∈ ps, p.2.2.length = 10)
    (hcand : candrow.length = 13) :
    (expandedRows ps candrow).length = 11 ∧
      ∀ i < 11, (TerminalBP.rowAt (expandedRows ps candrow) i).length = 13 := by
  have hpshape : Matrix10x13 (parentRows ps) := by
    unfold parentRows
    exact expandParentsGo_shape ps (List.replicate 10 (List.replicate 13 0)) initial_shape hps
  constructor
  · unfold expandedRows
    rw [List.length_append, hpshape.1]
    simp
  · intro i hi
    unfold TerminalBP.rowAt expandedRows
    by_cases hi10 : i < 10
    · have hlenp : (parentRows ps).length = 10 := hpshape.1
      have hip : i < (parentRows ps).length := by omega
      rw [List.getD_append (parentRows ps) [candrow] [] i hip]
      exact hpshape.2 i hi10
    · have hi_eq : i = 10 := by omega
      subst hi_eq
      have hle : (parentRows ps).length ≤ 10 := by rw [hpshape.1]
      rw [List.getD_append_right (parentRows ps) [candrow] [] 10 hle]
      rw [hpshape.1]
      simp [hcand]

/-- Reflection equality is definitional between the parent-expansion adapter and
the direct terminal object-color bridge. -/
theorem rowFamily_expansion_defeq :
    ParentSegmentProd.rowFamily11 = TerminalObjectColor.rowFamily11 := rfl

/-- End-to-end semantic coloring theorem for one unique-covering parent segment.
The trusted input is still only the fixed89 validator; parent expansion merely
produces the fixed11 row planes.  The semantic family is the canonical scalar
parent-row family plus the lane-local candidate row. -/
theorem terminalCertificateColoring_of_expandedRows_segment
    {full lane : Nat} {ps : List (Nat × Nat × List Nat)} {s : Nat × Nat × List Nat}
    {candrow : List Nat} {colors : List (List Nat)}
    (hvalid : valid89pair full (expandedRows ps candrow) colors = true)
    (hf : _root_.laneBit full lane = true)
    (hps : ∀ p ∈ ps, p.2.2.length = 10)
    (hs : s ∈ ps)
    (hin : s.1 ≤ lane ∧ lane < s.1 + s.2.1)
    (huniq : ∀ t ∈ ps, t.1 ≤ lane ∧ lane < t.1 + t.2.1 → t = s)
    (hcandlen : candrow.length = 13)
    (hcandne : (Finset.univ.filter fun (x : Fin 13) => (candrow.getD x.val 0).testBit lane) ≠ ∅)
    (hbig : ∀ A ∈ insert (Finset.univ.filter fun (x : Fin 13) => (candrow.getD x.val 0).testBit lane)
        ((Finset.univ.image fun i : Fin 10 => maskSet13 (s.2.2.getD i.val 0)).erase ∅),
      A.card ≠ 2) :
    E19TerminalColoringBridge.TerminalCertificateColoring
      (insert (Finset.univ.filter fun (x : Fin 13) => (candrow.getD x.val 0).testBit lane)
        ((Finset.univ.image fun i : Fin 10 => maskSet13 (s.2.2.getD i.val 0)).erase ∅)) := by
  have hroweq := rowFamily11_expandedRows_eraseEmpty_eq_insert_candidate
      ps s candrow lane hps hs hin huniq hcandne
  have hshape := (expandedRows_shape11 ps candrow hps hcandlen).2
  have hbigRows : ∀ A ∈ (TerminalObjectColor.rowFamily11 (expandedRows ps candrow) lane).erase ∅,
      A.card ≠ 2 := by
    change ∀ A ∈ (ParentSegmentProd.rowFamily11 (expandedRows ps candrow) lane).erase ∅,
      A.card ≠ 2
    rw [hroweq]
    exact hbig
  have hterm := terminalCertificateColoring_of_valid89pair_rowFamily hvalid hf hshape hbigRows
  change E19TerminalColoringBridge.TerminalCertificateColoring
    ((ParentSegmentProd.rowFamily11 (expandedRows ps candrow) lane).erase ∅) at hterm
  rwa [hroweq] at hterm


/-- Scalar row masks and bitplane-extracted candidate rows use exactly the same
`decode 13` finset representation as the catalog/state semantics. -/
theorem maskSet13_eq_decode (mask : Nat) :
    maskSet13 mask = E19AtomicMask.decode 13 mask := by
  ext x
  simp [maskSet13, E19AtomicMask.decode]

theorem candidateRow_eq_decode_of_planes (candrow : List Nat) (lane mask : Nat)
    (hmask : ∀ v < 13, (candrow.getD v 0).testBit lane = mask.testBit v) :
    (Finset.univ.filter fun (x : Fin 13) => (candrow.getD x.val 0).testBit lane) =
      E19AtomicMask.decode 13 mask := by
  ext x
  simp [E19AtomicMask.decode]
  exact hmask x.val x.isLt

end ExpansionObjectBridge


#print axioms ExpansionObjectBridge.terminalCertificateColoring_of_expandedRows_segment
