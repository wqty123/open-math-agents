import E19m.LowcliqueForwardSemanticScanPerm
import E19m.LowcliquePackReflection

/-!
Soundness bridge from packed-key isomorphism validation to exact row isomorphism.
-/

open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
open E19LowcliqueForwardReflection E19LowcliquePermMaskReflection E19LowcliqueForwardSemanticScanPerm
open E19LowcliquePackReflection

namespace E19LowcliquePackIsoReflection

theorem isoRowKeyFastPermOK_implies_isoRowOK {w added : Nat} {parent child : List Nat}
    {key depth : Nat}
    (hkey : keyedRowOK depth key child = true)
    (hparentlen : parent.length + 1 = depth)
    (h : isoRowKeyFastPermOK w added parent key = true) :
    isoRowOK w added parent child = true := by
  simp only [isoRowKeyFastPermOK, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨hp, hrrbound⟩, hkeyeq⟩
  rcases keyedRowOK_spec hkey with ⟨hchildlen, hwfchild, hchildkey⟩
  let rr := ((added :: parent).map (applyMaskPosFast 13 w)).insertionSort (· ≤ ·)
  have hrrlen : rr.length = child.length := by
    rw [hchildlen, ← hparentlen]
    dsimp [rr]
    rw [List.length_insertionSort]
    simp
  have hrows : child = rr := by
    apply packL_inj_bounded
    · exact wfBlocks_bounds_local hwfchild
    · exact hrrbound
    · exact hrrlen.symm
    · rw [← hchildkey, ← hkeyeq]
  have hfast : isoRowFastPermOK w added parent child = true := by
    simp only [isoRowFastPermOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hp, hrows⟩
  exact isoRowFastPermOK_implies_isoRowOK hfast

/-- Specialized packed-key soundness for the canonical row represented by the key itself.
No separate catalog well-formedness certificate is needed: a successful key comparison
already bounds the relabeled row, so unpacking the key recovers that row exactly. -/
theorem isoRowKeyFastPermOK_implies_isoRowOK_unpack {w added : Nat} {parent : List Nat}
    {key depth : Nat}
    (hparentlen : parent.length + 1 = depth)
    (h : isoRowKeyFastPermOK w added parent key = true) :
    isoRowOK w added parent (unpackP key depth) = true := by
  simp only [isoRowKeyFastPermOK, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨hp, hrrbound⟩, hkeyeq⟩
  let rr := ((added :: parent).map (applyMaskPosFast 13 w)).insertionSort (· ≤ ·)
  have hrrlen : rr.length = depth := by
    rw [← hparentlen]
    dsimp [rr]
    rw [List.length_insertionSort]
    simp
  have hunpack : unpackP key depth = rr := by
    rw [hkeyeq]
    exact unpackP_packL_bounded rr depth hrrbound hrrlen
  have hfast : isoRowFastPermOK w added parent (unpackP key depth) = true := by
    simp only [isoRowFastPermOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hp, hunpack⟩
  exact isoRowFastPermOK_implies_isoRowOK hfast

#print axioms isoRowKeyFastPermOK_implies_isoRowOK_unpack

#print axioms isoRowKeyFastPermOK_implies_isoRowOK

end E19LowcliquePackIsoReflection
