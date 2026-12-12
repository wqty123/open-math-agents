import E19m.LowcliqueForwardSemanticScanPerm
import E19m.LowcliqueRowTree
import E19m.LowcliqueColorWitnessReflection
import E19m.LowcliqueLegalChildReflection

/-!
Semantic positive-only scan certificates with tree-indexed target catalogs.

The row tree is only an indexing mechanism.  Soundness follows because every successful
lookup is a member of `RowTree.rows`; neither balance nor key ordering is trusted.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E E19BS
open E19LowcliqueForwardReflection E19LowcliqueListEvidence
open E19LowcliqueForwardFast2 E19LowcliqueForwardEvidence E19LowcliqueForwardReplay
open E19LowcliqueForwardScan E19LowcliqueViableIso E19LowcliqueForwardSemanticScan
open E19LowcliqueLegalCompute E19LowcliqueLegalComputeBridge E19LowcliqueLegalBitsetReflection
open E19LowcliqueForwardSemanticScanFast E19LowcliqueForwardSemanticScanPerm
open E19LowcliqueRowTree E19LowcliqueLegalChildReflection

namespace E19LowcliqueForwardSemanticScanTree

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

def scanActionPermTreeOK (parentTargets terminalTargets : RowTree) (parent : List Nat)
    (parentCost cand targetBits a payload : Nat) : Bool :=
  let child := (cand :: parent).insertionSort (· ≤ ·)
  if a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 then
    actionNegativeEvidenceOK child (costof (popc cand) + parentCost) a payload
  else if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    match lookup targets ti with
    | some target => isoRowFastPermOK w cand parent target
    | none => false
  else false

theorem scanActionPermTreeOK_sound_negative {parentTargets terminalTargets : RowTree}
    {parent : List Nat} {parentCost cand targetBits a payload : Nat}
    (hwfchild : wfBlocks ((cand :: parent).insertionSort (· ≤ ·)) = true)
    (hcostchild : costof (popc cand) + parentCost =
      costL ((cand :: parent).insertionSort (· ≤ ·)))
    (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5)
    (h : scanActionPermTreeOK parentTargets terminalTargets parent parentCost cand targetBits a payload = true) :
    ¬ ForwardGeneratorViable (insert (decode 13 cand) (stateOfMasks parent)) := by
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · unfold scanActionPermTreeOK at h
    rw [if_pos (Or.inl rfl : (0 : Nat) = 0 ∨ 0 = 1 ∨ 0 = 2 ∨ 0 = 4 ∨ 0 = 5)] at h
    have hn := actionNegativeEvidenceOK_sound hwfchild hcostchild (by norm_num) h
    rwa [stateOfMasks_sorted_cons cand parent] at hn
  · unfold scanActionPermTreeOK at h
    rw [if_pos (Or.inr (Or.inl rfl) : (1 : Nat) = 0 ∨ 1 = 1 ∨ 1 = 2 ∨ 1 = 4 ∨ 1 = 5)] at h
    have hn := actionNegativeEvidenceOK_sound hwfchild hcostchild (by norm_num) h
    rwa [stateOfMasks_sorted_cons cand parent] at hn
  · unfold scanActionPermTreeOK at h
    rw [if_pos (Or.inr (Or.inr (Or.inl rfl)) : (2 : Nat) = 0 ∨ 2 = 1 ∨ 2 = 2 ∨ 2 = 4 ∨ 2 = 5)] at h
    have hn := actionNegativeEvidenceOK_sound hwfchild hcostchild (by norm_num) h
    rwa [stateOfMasks_sorted_cons cand parent] at hn
  · unfold scanActionPermTreeOK at h
    rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inl rfl))) : (4 : Nat) = 0 ∨ 4 = 1 ∨ 4 = 2 ∨ 4 = 4 ∨ 4 = 5)] at h
    have hn := actionNegativeEvidenceOK_sound hwfchild hcostchild (by norm_num) h
    rwa [stateOfMasks_sorted_cons cand parent] at hn
  · unfold scanActionPermTreeOK at h
    rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inr rfl))) : (5 : Nat) = 0 ∨ 5 = 1 ∨ 5 = 2 ∨ 5 = 4 ∨ 5 = 5)] at h
    have hn := actionNegativeEvidenceOK_sound hwfchild hcostchild (by norm_num) h
    rwa [stateOfMasks_sorted_cons cand parent] at hn

theorem scanActionPermTreeOK_sound_iso_parent {parentTargets terminalTargets : RowTree}
    {parent : List Nat} {parentCost cand targetBits payload : Nat}
    (h : scanActionPermTreeOK parentTargets terminalTargets parent parentCost cand targetBits 7 payload = true) :
    ∃ target ∈ rows parentTargets, ∃ e : Fin 13 ≃ Fin 13,
      stateOfMasks target = img e (insert (decode 13 cand) (stateOfMasks parent)) := by
  unfold scanActionPermTreeOK at h
  have hnotneg : ¬ ((7 : Nat) = 0 ∨ 7 = 1 ∨ 7 = 2 ∨ 7 = 4 ∨ 7 = 5) := by norm_num
  rw [if_neg hnotneg] at h
  have hpos : (7 : Nat) = 7 ∨ 7 = 9 := Or.inl rfl
  rw [if_pos hpos] at h
  cases hl : lookup parentTargets (bits payload 0 targetBits) with
  | none =>
      simp [hl] at h
  | some target =>
      simp [hl] at h
      refine ⟨target, lookup_mem_rows hl, ?_⟩
      exact isoRowOK_sound (isoRowFastPermOK_implies_isoRowOK h)

theorem scanActionPermTreeOK_sound_iso_terminal {parentTargets terminalTargets : RowTree}
    {parent : List Nat} {parentCost cand targetBits payload : Nat}
    (h : scanActionPermTreeOK parentTargets terminalTargets parent parentCost cand targetBits 9 payload = true) :
    ∃ target ∈ rows terminalTargets, ∃ e : Fin 13 ≃ Fin 13,
      stateOfMasks target = img e (insert (decode 13 cand) (stateOfMasks parent)) := by
  unfold scanActionPermTreeOK at h
  have hnotneg : ¬ ((9 : Nat) = 0 ∨ 9 = 1 ∨ 9 = 2 ∨ 9 = 4 ∨ 9 = 5) := by norm_num
  rw [if_neg hnotneg] at h
  have hpos : (9 : Nat) = 7 ∨ 9 = 9 := Or.inr rfl
  rw [if_pos hpos] at h
  have hne : ¬ ((9 : Nat) = 7) := by norm_num
  rw [if_neg hne] at h
  cases hl : lookup terminalTargets (bits payload 0 targetBits) with
  | none =>
      simp [hl] at h
  | some target =>
      simp [hl] at h
      refine ⟨target, lookup_mem_rows hl, ?_⟩
      exact isoRowOK_sound (isoRowFastPermOK_implies_isoRowOK h)

theorem scanActionPermTreeOK_action_cases {parentTargets terminalTargets : RowTree}
    {parent : List Nat} {parentCost cand targetBits a payload : Nat}
    (h : scanActionPermTreeOK parentTargets terminalTargets parent parentCost cand targetBits a payload = true) :
    (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5) ∨ a = 7 ∨ a = 9 := by
  unfold scanActionPermTreeOK at h
  by_cases hneg : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5
  · exact Or.inl hneg
  · rw [if_neg hneg] at h
    by_cases hpos : a = 7 ∨ a = 9
    · exact Or.inr hpos
    · rw [if_neg hpos] at h
      contradiction

theorem scanActionPermTreeOK_sound_classified {parentTargets terminalTargets : RowTree}
    {parent : List Nat} {parentCost cand targetBits a payload : Nat}
    (hwfchild : wfBlocks ((cand :: parent).insertionSort (· ≤ ·)) = true)
    (hcostchild : costof (popc cand) + parentCost =
      costL ((cand :: parent).insertionSort (· ≤ ·)))
    (h : scanActionPermTreeOK parentTargets terminalTargets parent parentCost cand targetBits a payload = true) :
    (¬ ForwardGeneratorViable (insert (decode 13 cand) (stateOfMasks parent))) ∨
      (∃ target ∈ rows parentTargets, ∃ e : Fin 13 ≃ Fin 13,
        stateOfMasks target = img e (insert (decode 13 cand) (stateOfMasks parent))) ∨
      (∃ target ∈ rows terminalTargets, ∃ e : Fin 13 ≃ Fin 13,
        stateOfMasks target = img e (insert (decode 13 cand) (stateOfMasks parent))) := by
  rcases scanActionPermTreeOK_action_cases h with hneg | h7 | h9
  · exact Or.inl (scanActionPermTreeOK_sound_negative hwfchild hcostchild hneg h)
  · subst a
    exact Or.inr (Or.inl (scanActionPermTreeOK_sound_iso_parent h))
  · subst a
    exact Or.inr (Or.inr (scanActionPermTreeOK_sound_iso_terminal h))

theorem childDisposition_of_scanActionPermTreeOK {ι : Type*} (states : ι → Fam)
    {parentTargets terminalTargets : RowTree}
    (hrepP : ∀ row ∈ rows parentTargets, RepresentedState ι states (stateOfMasks row))
    (hrepT : ∀ row ∈ rows terminalTargets, RepresentedState ι states (stateOfMasks row))
    {parent : List Nat} {parentCost cand targetBits a payload : Nat}
    (hwfchild : wfBlocks ((cand :: parent).insertionSort (· ≤ ·)) = true)
    (hcostchild : costof (popc cand) + parentCost =
      costL ((cand :: parent).insertionSort (· ≤ ·)))
    (h : scanActionPermTreeOK parentTargets terminalTargets parent parentCost cand targetBits a payload = true) :
    ChildDisposition ι states (insert (decode 13 cand) (stateOfMasks parent)) := by
  rcases scanActionPermTreeOK_sound_classified hwfchild hcostchild h with hneg | hposP | hposT
  · exact Or.inr hneg
  · rcases hposP with ⟨target, htarget, e, heq⟩
    rcases hrepP target htarget with ⟨i, e0, hstate⟩
    left
    refine ⟨i, e.trans e0, ?_⟩
    rw [hstate, heq]
    exact img_trans e e0 _
  · rcases hposT with ⟨target, htarget, e, heq⟩
    rcases hrepT target htarget with ⟨i, e0, hstate⟩
    left
    refine ⟨i, e.trans e0, ?_⟩
    rw [hstate, heq]
    exact img_trans e e0 _

def consumeCertScanPermTree (parentTargets terminalTargets : RowTree)
    (rowP depth cost targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let parent := unpackP rowP depth
    let cand := candAt si
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    if scanActionPermTreeOK parentTargets terminalTargets parent cost cand targetBits a payload then
      consumeCertScanPermTree parentTargets terminalTargets rowP depth cost targetBits sis s2
    else (false, s2)

def checkRowCertPermTreeR (parentTargets terminalTargets : RowTree)
    (rowP depth targetBits : Nat) (s : BS) : Bool × BS :=
  let parent := unpackP rowP depth
  consumeCertScanPermTree parentTargets terminalTargets rowP depth (costL parent) targetBits
    (legalIndicesC parent (costL parent)) s

theorem consumeCertScanPermTree_sound_scan (parentTargets terminalTargets : RowTree)
    (rowP depth cost targetBits : Nat) :
    ∀ sis s,
      (consumeCertScanPermTree parentTargets terminalTargets rowP depth cost targetBits sis s).1 = true →
      ∀ si ∈ sis,
        ∃ a payload,
          scanActionPermTreeOK parentTargets terminalTargets (unpackP rowP depth) cost
            (candAt si) targetBits a payload = true
  | [], s, h, si, hmem => by simp at hmem
  | si :: sis, s, h, sj, hmem => by
      rcases hg : get s 4 with ⟨a, s1⟩
      rcases hp : get s1 (certPayloadWidth targetBits a) with ⟨payload, s2⟩
      simp only [consumeCertScanPermTree, hg, hp] at h
      by_cases ha : scanActionPermTreeOK parentTargets terminalTargets (unpackP rowP depth) cost
        (candAt si) targetBits a payload = true
      · rw [if_pos ha] at h
        rcases List.mem_cons.mp hmem with rfl | hsj
        · exact ⟨a, payload, ha⟩
        · exact consumeCertScanPermTree_sound_scan parentTargets terminalTargets rowP depth cost targetBits
            sis s2 h sj hsj
      · rw [if_neg ha] at h
        simp at h

/-- Representative-coordinate no-omission theorem for compressed-index tree scans. -/
theorem childDisposition_of_checkRowCertPermTreeR {ι : Type*} (states : ι → Fam)
    {parentTargets terminalTargets : RowTree}
    (hrepP : ∀ row ∈ rows parentTargets, RepresentedState ι states (stateOfMasks row))
    (hrepT : ∀ row ∈ rows terminalTargets, RepresentedState ι states (stateOfMasks row))
    (rowP depth targetBits : Nat) {s : BS}
    (haccept : (checkRowCertPermTreeR parentTargets terminalTargets rowP depth targetBits s).1 = true)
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
  change (consumeCertScanPermTree parentTargets terminalTargets rowP depth (costL parent) targetBits
    (legalIndicesC parent (costL parent)) s).1 = true at haccept
  obtain ⟨a, payload, haction⟩ :=
    consumeCertScanPermTree_sound_scan parentTargets terminalTargets rowP depth (costL parent) targetBits
      (legalIndicesC parent (costL parent)) s haccept si hsi
  have hactioncand : scanActionPermTreeOK parentTargets terminalTargets parent (costL parent) cand targetBits a payload = true := by
    simpa [parent, hcandeq] using haction
  have hwfchild : wfBlocks ((cand :: parent).insertionSort (· ≤ ·)) = true :=
    wfBlocks_sorted_cons_of_legal hwf hlegalbits
  have hcostchild : costof (popc cand) + costL parent =
      costL ((cand :: parent).insertionSort (· ≤ ·)) :=
    (costL_sorted_cons cand parent).symm
  have hdisp := childDisposition_of_scanActionPermTreeOK states hrepP hrepT hwfchild hcostchild hactioncand
  have hdec : decode 13 cand = Finset.map e.toEmbedding B := decode_encode (A := Finset.map e.toEmbedding B)
  rw [hdec, hstate] at hdisp
  exact childDisposition_transport_img states e hdisp

/-- Validate a concatenated sequence of same-depth row scans. -/
def checkRowsCertPermTreeR (parentTargets terminalTargets : RowTree)
    (depth targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | rowP :: rows, s =>
    let (ok,s1) := checkRowCertPermTreeR parentTargets terminalTargets rowP depth targetBits s
    if ok then checkRowsCertPermTreeR parentTargets terminalTargets depth targetBits rows s1
    else (false, s1)

#print axioms childDisposition_of_checkRowCertPermTreeR

end E19LowcliqueForwardSemanticScanTree
