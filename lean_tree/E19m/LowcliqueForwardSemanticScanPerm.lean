import E19m.LowcliqueForwardSemanticScanFast
import E19m.LowcliquePermMaskReflection

/-!
Semantic scan with kernel-cheap permutation validation.

This keeps the exact list-level row-equality semantics of `isoRowOK`, but replaces the
quadratic pairwise `permOK` computation by the bitwise accumulator `permMaskOK`, whose
soundness is proved once in `LowcliquePermMaskReflection`.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E E19BS
open E19LowcliqueForwardReflection E19LowcliqueListEvidence
open E19LowcliqueForwardFast2 E19LowcliqueForwardEvidence E19LowcliqueForwardReplay
open E19LowcliqueForwardScan E19LowcliqueViableIso E19LowcliqueForwardSemanticScan
open E19LowcliqueLegalCompute E19LowcliqueLegalComputeBridge
open E19LowcliqueForwardSemanticScanFast E19LowcliquePermMaskReflection

namespace E19LowcliqueForwardSemanticScanPerm


theorem map_applyMaskPosFast_eq (w : Nat) : ∀ xs : List Nat,
    xs.map (applyMaskPosFast 13 w) = xs.map (applyMaskPos 13 w)
  | [] => rfl
  | x :: xs => by
      simp [applyMaskPosFast_eq, map_applyMaskPosFast_eq w xs]

def isoRowFastPermOK (w added : Nat) (parent child : List Nat) : Bool :=
  permMaskOK w &&
    decide (child = ((added :: parent).map (applyMaskPosFast 13 w)).insertionSort (· ≤ ·))

theorem isoRowFastPermOK_implies_isoRowOK {w added : Nat} {parent child : List Nat}
    (h : isoRowFastPermOK w added parent child = true) :
    isoRowOK w added parent child = true := by
  simp only [isoRowFastPermOK, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [isoRowOK, Bool.and_eq_true, decide_eq_true_eq]
  have hchild : child = ((added :: parent).map (applyMaskPos 13 w)).insertionSort (· ≤ ·) := by
    simpa [applyMaskPosFast_eq, map_applyMaskPosFast_eq] using h.2
  exact ⟨permMaskOK_sound h.1, hchild⟩


theorem wfBlocks_insertionSort_of_wf {row : List Nat} (h : wfBlocks row = true) :
    wfBlocks (row.insertionSort (· ≤ ·)) = true := by
  have hp : (row.insertionSort (· ≤ ·)).Perm row := List.perm_insertionSort (· ≤ ·) row
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  constructor
  · intro x hx
    exact h.1 x ((List.Perm.mem_iff hp).mp hx)
  · exact (List.Perm.nodup_iff hp).mpr h.2

def scanActionPermOK (parentTargets terminalTargets : List (List Nat)) (parent : List Nat)
    (cand targetBits a payload : Nat) : Bool :=
  let child := (cand :: parent).insertionSort (· ≤ ·)
  if a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 then
    wfBlocks child &&
      negativeEvidenceOKRow child (decodeNegativeEvidence child a payload)
  else if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    wfBlocks (cand :: parent) && decide (ti < targets.length) &&
      isoRowFastPermOK w cand parent (targets.getD ti [])
  else false

theorem scanActionPermOK_implies_semantic {parentTargets terminalTargets : List (List Nat)}
    {parent : List Nat} {cand targetBits a payload : Nat}
    (h : scanActionPermOK parentTargets terminalTargets parent cand targetBits a payload = true) :
    scanActionSemOK parentTargets terminalTargets parent cand targetBits a payload = true := by
  unfold scanActionPermOK at h
  unfold scanActionSemOK
  by_cases hneg : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5
  · rw [if_pos hneg] at h ⊢
    exact h
  · rw [if_neg hneg] at h ⊢
    by_cases hpos : a = 7 ∨ a = 9
    · rw [if_pos hpos] at h ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rcases h with ⟨⟨hwf, hti⟩, hiso⟩
      exact ⟨⟨wfBlocks_insertionSort_of_wf hwf, hti⟩, isoRowFastPermOK_implies_isoRowOK hiso⟩
    · rw [if_neg hpos] at h ⊢
      exact h

def consumeCertScanPerm (parentTargets terminalTargets : List (List Nat))
    (rowP depth cost targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let parent := unpackP rowP depth
    let cand := candAt si
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    if scanActionPermOK parentTargets terminalTargets parent cand targetBits a payload then
      consumeCertScanPerm parentTargets terminalTargets rowP depth cost targetBits sis s2
    else (false, s2)

def checkRowCertPermR (parentTargets terminalTargets : List (List Nat))
    (rowP depth targetBits : Nat) (s : BS) : Bool × BS :=
  let parent := unpackP rowP depth
  consumeCertScanPerm parentTargets terminalTargets rowP depth (costL parent) targetBits
    (legalIndicesC parent (costL parent)) s


theorem consumeCertScanPerm_implies_semantic (parentTargets terminalTargets : List (List Nat))
    (rowP depth cost targetBits : Nat) :
    ∀ sis s,
      (consumeCertScanPerm parentTargets terminalTargets rowP depth cost targetBits sis s).1 = true →
      (consumeCertScan parentTargets terminalTargets rowP depth cost targetBits sis s).1 = true
  | [], s, h => h
  | si :: sis, s, h => by
      rcases hg : get s 4 with ⟨a, s1⟩
      rcases hp : get s1 (certPayloadWidth targetBits a) with ⟨payload, s2⟩
      simp only [consumeCertScanPerm, hg, hp] at h
      simp only [consumeCertScan, hg, hp]
      by_cases ha : scanActionPermOK parentTargets terminalTargets (unpackP rowP depth) (candAt si) targetBits a payload = true
      · rw [if_pos ha] at h
        have hasem := scanActionPermOK_implies_semantic ha
        rw [if_pos hasem]
        exact consumeCertScanPerm_implies_semantic parentTargets terminalTargets rowP depth cost targetBits sis s2 h
      · rw [if_neg ha] at h
        simp at h

theorem checkRowCertPermR_implies_checkRowCertR {parentTargets terminalTargets : List (List Nat)}
    {rowP depth targetBits : Nat} {s : BS}
    (h : (checkRowCertPermR parentTargets terminalTargets rowP depth targetBits s).1 = true) :
    (checkRowCertR parentTargets terminalTargets rowP depth targetBits s).1 = true := by
  exact consumeCertScanPerm_implies_semantic parentTargets terminalTargets rowP depth
    (costL (unpackP rowP depth)) targetBits (legalIndicesC (unpackP rowP depth) (costL (unpackP rowP depth))) s h

/-- Endpoint form of the accelerated permutation scan: acceptance yields the same
completion-relative child disposition as the original semantic scan. -/
theorem childDisposition_of_checkRowCertPermR {ι : Type*} (states : ι → Fam)
    {parentTargets terminalTargets : List (List Nat)}
    (hrepP : ∀ row ∈ parentTargets, RepresentedState ι states (stateOfMasks row))
    (hrepT : ∀ row ∈ terminalTargets, RepresentedState ι states (stateOfMasks row))
    (rowP depth targetBits : Nat) {s : BS}
    (haccept : (checkRowCertPermR parentTargets terminalTargets rowP depth targetBits s).1 = true)
    (hwf : wfBlocks (unpackP rowP depth) = true)
    {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)}
    (hstate : stateOfMasks (unpackP rowP depth) = img e W)
    (hlegal : Legal W B) :
    ChildDisposition ι states (insert B W) := by
  exact childDisposition_of_checkRowCertR states hrepP hrepT rowP depth targetBits
    (checkRowCertPermR_implies_checkRowCertR haccept) hwf hstate hlegal

/-- Validate a concatenated sequence of same-depth row scans. -/
def checkRowsCertPermR (parentTargets terminalTargets : List (List Nat))
    (depth targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | rowP :: rows, s =>
    let (ok,s1) := checkRowCertPermR parentTargets terminalTargets rowP depth targetBits s
    if ok then checkRowsCertPermR parentTargets terminalTargets depth targetBits rows s1
    else (false, s1)

#print axioms childDisposition_of_checkRowCertPermR

#print axioms scanActionPermOK_implies_semantic

end E19LowcliqueForwardSemanticScanPerm
