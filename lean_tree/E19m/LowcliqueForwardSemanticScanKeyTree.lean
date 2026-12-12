import E19m.LowcliqueForwardSemanticScanPerm
import E19m.LowcliqueKeyTree
import E19m.LowcliquePackIsoReflection
import E19m.LowcliqueColorWitnessReflection
import E19m.LowcliqueLegalChildReflection

/-!
Semantic positive-only scan certificates with tree-indexed target catalogs.

The row tree is only an indexing mechanism.  Soundness follows because every successful
lookup is a member of `KeyTree.rows`; neither balance nor key ordering is trusted.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E E19BS
open E19LowcliqueForwardReflection E19LowcliqueListEvidence
open E19LowcliqueForwardFast2 E19LowcliqueForwardEvidence E19LowcliqueForwardReplay
open E19LowcliqueForwardScan E19LowcliqueViableIso E19LowcliqueForwardSemanticScan
open E19LowcliqueLegalCompute E19LowcliqueLegalComputeBridge E19LowcliqueLegalBitsetReflection
open E19LowcliqueForwardSemanticScanFast E19LowcliqueForwardSemanticScanPerm
open E19LowcliqueKeyTree E19LowcliqueLegalChildReflection
open E19LowcliquePackReflection E19LowcliquePackIsoReflection

namespace E19LowcliqueForwardSemanticScanKeyTree

/-- Validate negative scan evidence; chromatic-horizon witnesses use the direct
packed positive coloring checker instead of materializing color groups.  The cost is
supplied incrementally by the caller. -/
def actionNegativeEvidenceOK (child : List Nat) (cost a payload : Nat) : Bool :=
  if a = 5 then
    E19LowcliqueForwardFast2.lowColorDirectWitnessOK child cost payload
  else if a = 4 then
    degBreachOK child cost payload
  else
    negativeEvidenceOKRow child (decodeNegativeEvidence child a payload)

theorem actionNegativeEvidenceOK_sound {child : List Nat} {cost a payload : Nat}
    (hwf : wfBlocks child = true) (hcost : cost = costL child)
    (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5)
    (h : actionNegativeEvidenceOK child cost a payload = true) :
    ¬ ForwardGeneratorViable (stateOfMasks child) := by
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · unfold actionNegativeEvidenceOK at h
    rw [if_neg (by norm_num : (0 : Nat) ≠ 5), if_neg (by norm_num : (0 : Nat) ≠ 4)] at h
    exact negativeEvidenceOKRow_sound hwf h
  · unfold actionNegativeEvidenceOK at h
    rw [if_neg (by norm_num : (1 : Nat) ≠ 5), if_neg (by norm_num : (1 : Nat) ≠ 4)] at h
    exact negativeEvidenceOKRow_sound hwf h
  · unfold actionNegativeEvidenceOK at h
    rw [if_neg (by norm_num : (2 : Nat) ≠ 5), if_neg (by norm_num : (2 : Nat) ≠ 4)] at h
    exact negativeEvidenceOKRow_sound hwf h
  · unfold actionNegativeEvidenceOK at h
    rw [if_neg (by norm_num : (4 : Nat) ≠ 5), if_pos rfl] at h
    subst cost
    exact degBreachOK_not_forwardViable_wf hwf h
  · unfold actionNegativeEvidenceOK at h
    rw [if_pos rfl] at h
    subst cost
    exact E19LowcliqueColorWitnessReflection.lowColorDirectWitnessOK_not_forwardViable_wf hwf h

def scanActionPermKeyTreeOK (parentTargets terminalTargets : KeyTree) (parent : List Nat)
    (parentCost cand targetBits a payload : Nat) : Bool :=
  let child := (cand :: parent).insertionSort (· ≤ ·)
  if a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 then
    actionNegativeEvidenceOK child (costof (popc cand) + parentCost) a payload
  else if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    match lookup targets ti with
    | some key => isoRowKeyFastPermOK w cand parent key
    | none => false
  else false

/-- Exact-row specification for a packed-key catalog. -/
def keyCatalogSpec (targets : KeyTree) (rowOf : Nat → List Nat) (depth : Nat) : Prop :=
  ∀ idx key, lookup targets idx = some key →
    keyedRowOK depth key (rowOf idx) = true

theorem scanActionPermKeyTreeOK_sound_negative {parentTargets terminalTargets : KeyTree}
    {parent : List Nat} {parentCost cand targetBits a payload : Nat}
    (hwfchild : wfBlocks ((cand :: parent).insertionSort (· ≤ ·)) = true)
    (hcostchild : costof (popc cand) + parentCost =
      costL ((cand :: parent).insertionSort (· ≤ ·)))
    (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5)
    (h : scanActionPermKeyTreeOK parentTargets terminalTargets parent parentCost cand targetBits a payload = true) :
    ¬ ForwardGeneratorViable (insert (decode 13 cand) (stateOfMasks parent)) := by
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · unfold scanActionPermKeyTreeOK at h
    rw [if_pos (Or.inl rfl : (0 : Nat) = 0 ∨ 0 = 1 ∨ 0 = 2 ∨ 0 = 4 ∨ 0 = 5)] at h
    have hn := actionNegativeEvidenceOK_sound hwfchild hcostchild (by norm_num) h
    rwa [stateOfMasks_sorted_cons cand parent] at hn
  · unfold scanActionPermKeyTreeOK at h
    rw [if_pos (Or.inr (Or.inl rfl) : (1 : Nat) = 0 ∨ 1 = 1 ∨ 1 = 2 ∨ 1 = 4 ∨ 1 = 5)] at h
    have hn := actionNegativeEvidenceOK_sound hwfchild hcostchild (by norm_num) h
    rwa [stateOfMasks_sorted_cons cand parent] at hn
  · unfold scanActionPermKeyTreeOK at h
    rw [if_pos (Or.inr (Or.inr (Or.inl rfl)) : (2 : Nat) = 0 ∨ 2 = 1 ∨ 2 = 2 ∨ 2 = 4 ∨ 2 = 5)] at h
    have hn := actionNegativeEvidenceOK_sound hwfchild hcostchild (by norm_num) h
    rwa [stateOfMasks_sorted_cons cand parent] at hn
  · unfold scanActionPermKeyTreeOK at h
    rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inl rfl))) : (4 : Nat) = 0 ∨ 4 = 1 ∨ 4 = 2 ∨ 4 = 4 ∨ 4 = 5)] at h
    have hn := actionNegativeEvidenceOK_sound hwfchild hcostchild (by norm_num) h
    rwa [stateOfMasks_sorted_cons cand parent] at hn
  · unfold scanActionPermKeyTreeOK at h
    rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inr rfl))) : (5 : Nat) = 0 ∨ 5 = 1 ∨ 5 = 2 ∨ 5 = 4 ∨ 5 = 5)] at h
    have hn := actionNegativeEvidenceOK_sound hwfchild hcostchild (by norm_num) h
    rwa [stateOfMasks_sorted_cons cand parent] at hn

theorem scanActionPermKeyTreeOK_sound_iso_parent {parentTargets terminalTargets : KeyTree}
    {parent : List Nat} {parentCost cand targetBits payload : Nat}
    (h : scanActionPermKeyTreeOK parentTargets terminalTargets parent parentCost cand targetBits 7 payload = true) :
    ∃ idx key, lookup parentTargets idx = some key ∧ ∃ e : Fin 13 ≃ Fin 13,
      stateOfMasks (unpackP key (parent.length + 1)) =
        img e (insert (decode 13 cand) (stateOfMasks parent)) := by
  unfold scanActionPermKeyTreeOK at h
  have hnotneg : ¬ ((7 : Nat) = 0 ∨ 7 = 1 ∨ 7 = 2 ∨ 7 = 4 ∨ 7 = 5) := by norm_num
  rw [if_neg hnotneg] at h
  have hpos : (7 : Nat) = 7 ∨ 7 = 9 := Or.inl rfl
  rw [if_pos hpos] at h
  cases hl : lookup parentTargets (bits payload 0 targetBits) with
  | none =>
      simp [hl] at h
  | some key =>
      simp [hl] at h
      refine ⟨bits payload 0 targetBits, key, hl, ?_⟩
      exact isoRowOK_sound (isoRowKeyFastPermOK_implies_isoRowOK_unpack rfl h)

theorem scanActionPermKeyTreeOK_sound_iso_terminal {parentTargets terminalTargets : KeyTree}
    {parent : List Nat} {parentCost cand targetBits payload : Nat}
    (h : scanActionPermKeyTreeOK parentTargets terminalTargets parent parentCost cand targetBits 9 payload = true) :
    ∃ idx key, lookup terminalTargets idx = some key ∧ ∃ e : Fin 13 ≃ Fin 13,
      stateOfMasks (unpackP key (parent.length + 1)) =
        img e (insert (decode 13 cand) (stateOfMasks parent)) := by
  unfold scanActionPermKeyTreeOK at h
  have hnotneg : ¬ ((9 : Nat) = 0 ∨ 9 = 1 ∨ 9 = 2 ∨ 9 = 4 ∨ 9 = 5) := by norm_num
  rw [if_neg hnotneg] at h
  have hpos : (9 : Nat) = 7 ∨ 9 = 9 := Or.inr rfl
  rw [if_pos hpos] at h
  have hne : ¬ ((9 : Nat) = 7) := by norm_num
  rw [if_neg hne] at h
  cases hl : lookup terminalTargets (bits payload 0 targetBits) with
  | none =>
      simp [hl] at h
  | some key =>
      simp [hl] at h
      refine ⟨bits payload 0 targetBits, key, hl, ?_⟩
      exact isoRowOK_sound (isoRowKeyFastPermOK_implies_isoRowOK_unpack rfl h)

theorem scanActionPermKeyTreeOK_action_cases {parentTargets terminalTargets : KeyTree}
    {parent : List Nat} {parentCost cand targetBits a payload : Nat}
    (h : scanActionPermKeyTreeOK parentTargets terminalTargets parent parentCost cand targetBits a payload = true) :
    (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5) ∨ a = 7 ∨ a = 9 := by
  unfold scanActionPermKeyTreeOK at h
  by_cases hneg : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5
  · exact Or.inl hneg
  · rw [if_neg hneg] at h
    by_cases hpos : a = 7 ∨ a = 9
    · exact Or.inr hpos
    · rw [if_neg hpos] at h
      contradiction

theorem scanActionPermKeyTreeOK_sound_classified {parentTargets terminalTargets : KeyTree}
    {parent : List Nat} {parentCost cand targetBits a payload : Nat}
    (hwfchild : wfBlocks ((cand :: parent).insertionSort (· ≤ ·)) = true)
    (hcostchild : costof (popc cand) + parentCost =
      costL ((cand :: parent).insertionSort (· ≤ ·)))
    (h : scanActionPermKeyTreeOK parentTargets terminalTargets parent parentCost cand targetBits a payload = true) :
    (¬ ForwardGeneratorViable (insert (decode 13 cand) (stateOfMasks parent))) ∨
      (∃ idx key, lookup parentTargets idx = some key ∧ ∃ e : Fin 13 ≃ Fin 13,
        stateOfMasks (unpackP key (parent.length + 1)) =
          img e (insert (decode 13 cand) (stateOfMasks parent))) ∨
      (∃ idx key, lookup terminalTargets idx = some key ∧ ∃ e : Fin 13 ≃ Fin 13,
        stateOfMasks (unpackP key (parent.length + 1)) =
          img e (insert (decode 13 cand) (stateOfMasks parent))) := by
  rcases scanActionPermKeyTreeOK_action_cases h with hneg | h7 | h9
  · exact Or.inl (scanActionPermKeyTreeOK_sound_negative hwfchild hcostchild hneg h)
  · subst a
    exact Or.inr (Or.inl (scanActionPermKeyTreeOK_sound_iso_parent h))
  · subst a
    exact Or.inr (Or.inr (scanActionPermKeyTreeOK_sound_iso_terminal h))

theorem childDisposition_of_scanActionPermKeyTreeOK {ι : Type*} (states : ι → Fam)
    {parentTargets terminalTargets : KeyTree}
    {parent : List Nat}
    (hrepP : ∀ idx key, lookup parentTargets idx = some key →
      RepresentedState ι states (stateOfMasks (unpackP key (parent.length + 1))))
    (hrepT : ∀ idx key, lookup terminalTargets idx = some key →
      RepresentedState ι states (stateOfMasks (unpackP key (parent.length + 1))))
    {parentCost cand targetBits a payload : Nat}
    (hwfchild : wfBlocks ((cand :: parent).insertionSort (· ≤ ·)) = true)
    (hcostchild : costof (popc cand) + parentCost =
      costL ((cand :: parent).insertionSort (· ≤ ·)))
    (h : scanActionPermKeyTreeOK parentTargets terminalTargets parent parentCost cand targetBits a payload = true) :
    ChildDisposition ι states (insert (decode 13 cand) (stateOfMasks parent)) := by
  rcases scanActionPermKeyTreeOK_sound_classified hwfchild hcostchild h with hneg | hposP | hposT
  · exact Or.inr hneg
  · rcases hposP with ⟨idx, key, htarget, e, heq⟩
    rcases hrepP idx key htarget with ⟨i, e0, hstate⟩
    left
    refine ⟨i, e.trans e0, ?_⟩
    rw [hstate, heq]
    exact img_trans e e0 _
  · rcases hposT with ⟨idx, key, htarget, e, heq⟩
    rcases hrepT idx key htarget with ⟨i, e0, hstate⟩
    left
    refine ⟨i, e.trans e0, ?_⟩
    rw [hstate, heq]
    exact img_trans e e0 _

def consumeCertScanPermKeyTree (parentTargets terminalTargets : KeyTree)
    (rowP depth cost targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let parent := unpackP rowP depth
    let cand := candAt si
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    if scanActionPermKeyTreeOK parentTargets terminalTargets parent cost cand targetBits a payload then
      consumeCertScanPermKeyTree parentTargets terminalTargets rowP depth cost targetBits sis s2
    else (false, s2)

def checkRowCertPermKeyTreeR (parentTargets terminalTargets : KeyTree)
    (rowP depth targetBits : Nat) (s : BS) : Bool × BS :=
  let parent := unpackP rowP depth
  consumeCertScanPermKeyTree parentTargets terminalTargets rowP depth (costL parent) targetBits
    (legalIndicesC parent (costL parent)) s

theorem consumeCertScanPermKeyTree_sound_scan (parentTargets terminalTargets : KeyTree)
    (rowP depth cost targetBits : Nat) :
    ∀ sis s,
      (consumeCertScanPermKeyTree parentTargets terminalTargets rowP depth cost targetBits sis s).1 = true →
      ∀ si ∈ sis,
        ∃ a payload,
          scanActionPermKeyTreeOK parentTargets terminalTargets (unpackP rowP depth) cost
            (candAt si) targetBits a payload = true
  | [], s, h, si, hmem => by simp at hmem
  | si :: sis, s, h, sj, hmem => by
      rcases hg : get s 4 with ⟨a, s1⟩
      rcases hp : get s1 (certPayloadWidth targetBits a) with ⟨payload, s2⟩
      simp only [consumeCertScanPermKeyTree, hg, hp] at h
      by_cases ha : scanActionPermKeyTreeOK parentTargets terminalTargets (unpackP rowP depth) cost
        (candAt si) targetBits a payload = true
      · rw [if_pos ha] at h
        rcases List.mem_cons.mp hmem with rfl | hsj
        · exact ⟨a, payload, ha⟩
        · exact consumeCertScanPermKeyTree_sound_scan parentTargets terminalTargets rowP depth cost targetBits
            sis s2 h sj hsj
      · rw [if_neg ha] at h
        simp at h

/-- Canonical exact row represented by a key-catalog index. -/
def rowOfKeyLookup (targets : KeyTree) (depth idx : Nat) : List Nat :=
  unpackP ((lookup targets idx).getD 0) depth

theorem keyCatalogSpec_of_keyTreeRowsOK {targets : KeyTree} {depth : Nat}
    (h : keyTreeRowsOK depth targets = true) :
    keyCatalogSpec targets (rowOfKeyLookup targets depth) depth := by
  intro idx key hlu
  have hk := keyRowCanonicalOK_keyed (keyTreeRowsOK_sound h hlu)
  simpa [rowOfKeyLookup, hlu] using hk

#print axioms keyCatalogSpec_of_keyTreeRowsOK

/-- Representative-coordinate no-omission theorem for compressed-index tree scans. -/
theorem childDisposition_of_checkRowCertPermKeyTreeR {ι : Type*} (states : ι → Fam)
    {parentTargets terminalTargets : KeyTree}
    (rowP depth targetBits : Nat)
    (hrepP : ∀ idx key, lookup parentTargets idx = some key →
      RepresentedState ι states (stateOfMasks (unpackP key (depth + 1))))
    (hrepT : ∀ idx key, lookup terminalTargets idx = some key →
      RepresentedState ι states (stateOfMasks (unpackP key (depth + 1))))
    {s : BS}
    (haccept : (checkRowCertPermKeyTreeR parentTargets terminalTargets rowP depth targetBits s).1 = true)
    (hwf : wfBlocks (unpackP rowP depth) = true)
    {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)}
    (hstate : stateOfMasks (unpackP rowP depth) = img e W)
    (hlegal : Legal W B) :
    ChildDisposition ι states (insert B W) := by
  let parent := unpackP rowP depth
  let cand := encode (Finset.map e.toEmbedding B)
  have hlegalbits : legalBits parent cand = true :=
    encode_map_legalBits_of_legal hwf hstate hlegal
  obtain ⟨si, hsi, hcandeq⟩ := legalIndicesR_complete (row := parent) (cost := costL parent)
    rfl hlegalbits
  rw [legalIndicesR_eq_legalIndicesC] at hsi
  change (consumeCertScanPermKeyTree parentTargets terminalTargets rowP depth (costL parent) targetBits
    (legalIndicesC parent (costL parent)) s).1 = true at haccept
  obtain ⟨a, payload, haction⟩ :=
    consumeCertScanPermKeyTree_sound_scan parentTargets terminalTargets rowP depth (costL parent) targetBits
      (legalIndicesC parent (costL parent)) s haccept si hsi
  have hactioncand : scanActionPermKeyTreeOK parentTargets terminalTargets parent (costL parent) cand targetBits a payload = true := by
    simpa [parent, hcandeq] using haction
  have hwfchild : wfBlocks ((cand :: parent).insertionSort (· ≤ ·)) = true :=
    wfBlocks_sorted_cons_of_legal hwf hlegalbits
  have hcostchild : costof (popc cand) + costL parent =
      costL ((cand :: parent).insertionSort (· ≤ ·)) :=
    (costL_sorted_cons cand parent).symm
  have hlenparent : parent.length = depth := by
    dsimp [parent]
    exact length_unpackP rowP depth
  have hrepP' : ∀ idx key, lookup parentTargets idx = some key →
      RepresentedState ι states (stateOfMasks (unpackP key (parent.length + 1))) := by
    intro idx key hlk
    rw [hlenparent]
    exact hrepP idx key hlk
  have hrepT' : ∀ idx key, lookup terminalTargets idx = some key →
      RepresentedState ι states (stateOfMasks (unpackP key (parent.length + 1))) := by
    intro idx key hlk
    rw [hlenparent]
    exact hrepT idx key hlk
  have hdisp := childDisposition_of_scanActionPermKeyTreeOK states hrepP' hrepT' hwfchild hcostchild hactioncand
  have hdec : decode 13 cand = Finset.map e.toEmbedding B := decode_encode (A := Finset.map e.toEmbedding B)
  rw [hdec, hstate] at hdisp
  exact childDisposition_transport_img states e hdisp

/-- Validate a concatenated sequence of same-depth row scans. -/
def checkRowsCertPermKeyTreeR (parentTargets terminalTargets : KeyTree)
    (depth targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | rowP :: rows, s =>
    let (ok,s1) := checkRowCertPermKeyTreeR parentTargets terminalTargets rowP depth targetBits s
    if ok then checkRowsCertPermKeyTreeR parentTargets terminalTargets depth targetBits rows s1
    else (false, s1)

#print axioms childDisposition_of_checkRowCertPermKeyTreeR

end E19LowcliqueForwardSemanticScanKeyTree
