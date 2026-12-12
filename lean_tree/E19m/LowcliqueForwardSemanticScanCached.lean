import E19m.LowcliqueForwardSemanticScanFast
import E19m.LowcliqueForwardCachedIso

/-!
Cached-positive-iso variant of the semantic scan.

The stream format is unchanged: positive actions still carry `(targetIndex,w)` in the
payload.  Validation first finds `w` in a per-parent cache of validated relabeled parent
rows, so the expensive parent relabeling/sorting is kernel-checked once per distinct
permutation rather than once per transition event.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E E19BS
open E19LowcliqueForwardReflection E19LowcliqueListEvidence
open E19LowcliqueForwardFast2 E19LowcliqueForwardEvidence E19LowcliqueForwardReplay
open E19LowcliqueForwardScan E19LowcliqueViableIso E19LowcliqueForwardSemanticScan
open E19LowcliqueLegalCompute E19LowcliqueLegalComputeBridge
open E19LowcliqueForwardSemanticScanFast E19LowcliqueForwardCachedIso

namespace E19LowcliqueForwardSemanticScanCached

/-- Positive iso validation by scanning a small per-parent permutation cache. -/
def isoRowCachedScanOK (entries : List (Nat × List Nat)) (w cand : Nat) (target : List Nat) : Bool :=
  entries.any fun e =>
    decide (e.1 = w) &&
      decide (target = List.orderedInsert (· ≤ ·) (applyMaskPos 13 e.1 cand) e.2)

/-- Cached scan action: negative actions are unchanged; positive iso actions use the cache. -/
def scanActionCachedOK (isoEntries : List (Nat × List Nat))
    (parentTargets terminalTargets : List (List Nat)) (parent : List Nat)
    (cand targetBits a payload : Nat) : Bool :=
  let child := (cand :: parent).insertionSort (· ≤ ·)
  if a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 then
    wfBlocks child &&
      negativeEvidenceOKRow child (decodeNegativeEvidence child a payload)
  else if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    wfBlocks child && decide (ti < targets.length) &&
      isoRowCachedScanOK isoEntries w cand (targets.getD ti [])
  else false

def consumeCertScanCached (isoEntries : List (Nat × List Nat))
    (parentTargets terminalTargets : List (List Nat))
    (rowP depth cost targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let parent := unpackP rowP depth
    let cand := candAt si
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    if scanActionCachedOK isoEntries parentTargets terminalTargets parent cand targetBits a payload then
      consumeCertScanCached isoEntries parentTargets terminalTargets rowP depth cost targetBits sis s2
    else (false, s2)

def checkRowCertCachedR (isoEntries : List (Nat × List Nat))
    (parentTargets terminalTargets : List (List Nat))
    (rowP depth targetBits : Nat) (s : BS) : Bool × BS :=
  let parent := unpackP rowP depth
  consumeCertScanCached isoEntries parentTargets terminalTargets rowP depth (costL parent) targetBits
    (legalIndicesC parent (costL parent)) s

end E19LowcliqueForwardSemanticScanCached
