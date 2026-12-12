import E19m.LowcliqueForwardFast2
import E19m.LowcliqueForwardEvidence
import E19m.LowcliqueForwardReplay
import E19m.LowcliqueForwardScan
import E19m.LowcliqueViableIso

/-!
# Semantic scan-event decoder for lowclique forward certificates

The compact stream stores implementation witnesses, but validation first expands them
into the list-level semantic evidence format.  Consequently no negative-direction
correctness theorem is needed for the compressed implementation checkers: whatever is
decoded is independently checked by the proved semantic validators.
-/

open Finset E19Atomic E19AtomicMask E19Sat E19E2E E19BS
open E19LowcliqueForwardReflection E19LowcliqueListEvidence
open E19LowcliqueForwardFast2 E19LowcliqueForwardEvidence E19LowcliqueForwardReplay E19LowcliqueForwardScan E19LowcliqueViableIso

namespace E19LowcliqueForwardSemanticScan

def certPayloadWidth (targetBits a : Nat) : Nat :=
  if a = 0 ∨ a = 4 then 4
  else if a = 1 then 24
  else if a = 2 then 11
  else if a = 5 then 33
  else if a = 7 ∨ a = 9 then targetBits + 65
  else 0

def masksAtIndices (row : List Nat) (ixs : List Nat) : List Nat :=
  ixs.map fun i => row.getD i 0

def masksAtSplit (row : List Nat) (split : Nat) : List Nat :=
  (row.zipIdx.filter fun bi => split.testBit bi.2).map Prod.fst

def colorGroupsOfPacking (row : List Nat) (k packed : Nat) : List (List Nat) :=
  (List.range k).map fun c =>
    (row.zipIdx.filter fun bi => col3 packed bi.2 = c).map Prod.fst

/-- Decode one compressed negative witness.  K6/connectivity/color payloads use positions
in the sorted child row, exactly as produced by the external enumeration. -/
def decodeNegativeEvidence (child : List Nat) (a payload : Nat) : ChildEvidence :=
  if a = 0 then .rep payload
  else if a = 1 then .k6 (masksAtIndices child (idxs6 payload))
  else if a = 2 then .conn (masksAtSplit child payload)
  else if a = 4 then .degree payload
  else if a = 5 then
    let cost := costL child
    let r := min (11 - child.length) ((23 - cost) / 2)
    .lowColor (colorGroupsOfPacking child (5 - r) payload)
  else .rep 0

/-- Validate decoded negative evidence directly against the sorted child row. -/
def negativeEvidenceOKRow (child : List Nat) : ChildEvidence → Bool
  | .rep v => repBreachOK child v
  | .k6 bs => k6BreachOK child bs
  | .conn inside => connBreachOK child inside
  | .degree i => degBreachOK child (costL child) i
  | .lowColor groups => lowColorBreachOK child (costL child) groups
  | .iso _ => false

/-- Validate one scan action semantically.  Positive iso actions carry the catalog target
index in the low `targetBits` bits and the 13-vertex permutation in the next 65 bits. -/
def scanActionSemOK (parentTargets terminalTargets : List (List Nat)) (parent : List Nat)
    (cand targetBits a payload : Nat) : Bool :=
  let child := (cand :: parent).insertionSort (· ≤ ·)
  if a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 then
    wfBlocks child &&
      negativeEvidenceOKRow child (decodeNegativeEvidence child a payload)
  else if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    wfBlocks child && decide (ti < targets.length) && isoRowOK w cand parent (targets.getD ti [])
  else false

def consumeCertScan (parentTargets terminalTargets : List (List Nat))
    (rowP depth cost targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let parent := unpackP rowP depth
    let cand := candAt si
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    if scanActionSemOK parentTargets terminalTargets parent cand targetBits a payload then
      consumeCertScan parentTargets terminalTargets rowP depth cost targetBits sis s2
    else (false, s2)

def checkRowCert (parentTargets terminalTargets : List (List Nat))
    (rowP depth targetBits : Nat) (s : BS) : Bool × BS :=
  let cost := rowCostP rowP depth
  consumeCertScan parentTargets terminalTargets rowP depth cost targetBits
    (legalIndicesFastP rowP depth cost) s

def checkRowsCert (parentTargets terminalTargets : List (List Nat))
    (depth targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | row :: rows, s =>
    let (ok,s1) := checkRowCert parentTargets terminalTargets row depth targetBits s
    if ok then checkRowsCert parentTargets terminalTargets depth targetBits rows s1
    else (false, s1)


theorem bool_and2_true {x y : Bool} (h : (x && y) = true) :
    x = true ∧ y = true := by
  simpa only [Bool.and_eq_true] using h

theorem bool_and3_true {x y z : Bool} (h : (x && y && z) = true) :
    x = true ∧ y = true ∧ z = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem negativeEvidenceOKRow_sound {child : List Nat} (hwf : wfBlocks child = true)
    {ev : ChildEvidence} (h : negativeEvidenceOKRow child ev = true) :
    ¬ ForwardGeneratorViable (stateOfMasks child) := by
  cases ev with
  | rep v => exact repBreachOK_not_forwardViable_wf hwf h
  | k6 bs => exact k6BreachOK_not_forwardViable_wf hwf h
  | conn inside => exact connBreachOK_not_forwardViable_wf hwf h
  | degree i => exact degBreachOK_not_forwardViable_wf hwf h
  | lowColor groups => exact lowColorBreachOK_not_forwardViable_wf hwf h
  | iso w => contradiction

theorem stateOfMasks_sorted_cons (cand : Nat) (parent : List Nat) :
    stateOfMasks ((cand :: parent).insertionSort (· ≤ ·)) =
      insert (decode 13 cand) (stateOfMasks parent) := by
  calc
    stateOfMasks ((cand :: parent).insertionSort (· ≤ ·)) =
        stateOfMasks (cand :: parent) :=
      stateOfMasks_perm (List.perm_insertionSort _ _)
    _ = insert (decode 13 cand) (stateOfMasks parent) := stateOfMasks_cons cand parent

theorem scanActionSemOK_sound_negative {parentTargets terminalTargets : List (List Nat)}
    {parent : List Nat} {cand targetBits a payload : Nat}
    (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5)
    (h : scanActionSemOK parentTargets terminalTargets parent cand targetBits a payload = true) :
    ¬ ForwardGeneratorViable (insert (decode 13 cand) (stateOfMasks parent)) := by
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · unfold scanActionSemOK at h
    rw [if_pos (Or.inl rfl : (0 : Nat) = 0 ∨ 0 = 1 ∨ 0 = 2 ∨ 0 = 4 ∨ 0 = 5)] at h
    rcases bool_and2_true h with ⟨hwf, hev⟩
    have hn := negativeEvidenceOKRow_sound hwf hev
    rwa [stateOfMasks_sorted_cons cand parent] at hn
  · unfold scanActionSemOK at h
    rw [if_pos (Or.inr (Or.inl rfl) : (1 : Nat) = 0 ∨ 1 = 1 ∨ 1 = 2 ∨ 1 = 4 ∨ 1 = 5)] at h
    rcases bool_and2_true h with ⟨hwf, hev⟩
    have hn := negativeEvidenceOKRow_sound hwf hev
    rwa [stateOfMasks_sorted_cons cand parent] at hn
  · unfold scanActionSemOK at h
    rw [if_pos (Or.inr (Or.inr (Or.inl rfl)) : (2 : Nat) = 0 ∨ 2 = 1 ∨ 2 = 2 ∨ 2 = 4 ∨ 2 = 5)] at h
    rcases bool_and2_true h with ⟨hwf, hev⟩
    have hn := negativeEvidenceOKRow_sound hwf hev
    rwa [stateOfMasks_sorted_cons cand parent] at hn
  · unfold scanActionSemOK at h
    rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inl rfl))) : (4 : Nat) = 0 ∨ 4 = 1 ∨ 4 = 2 ∨ 4 = 4 ∨ 4 = 5)] at h
    rcases bool_and2_true h with ⟨hwf, hev⟩
    have hn := negativeEvidenceOKRow_sound hwf hev
    rwa [stateOfMasks_sorted_cons cand parent] at hn
  · unfold scanActionSemOK at h
    rw [if_pos (Or.inr (Or.inr (Or.inr (Or.inr rfl))) : (5 : Nat) = 0 ∨ 5 = 1 ∨ 5 = 2 ∨ 5 = 4 ∨ 5 = 5)] at h
    rcases bool_and2_true h with ⟨hwf, hev⟩
    have hn := negativeEvidenceOKRow_sound hwf hev
    rwa [stateOfMasks_sorted_cons cand parent] at hn


theorem scanActionSemOK_sound_iso_parent {parentTargets terminalTargets : List (List Nat)}
    {parent : List Nat} {cand targetBits payload : Nat}
    (h : scanActionSemOK parentTargets terminalTargets parent cand targetBits 7 payload = true) :
    ∃ target ∈ parentTargets, ∃ e : Fin 13 ≃ Fin 13,
      stateOfMasks target = img e (insert (decode 13 cand) (stateOfMasks parent)) := by
  unfold scanActionSemOK at h
  have hnotneg : ¬ ((7 : Nat) = 0 ∨ 7 = 1 ∨ 7 = 2 ∨ 7 = 4 ∨ 7 = 5) := by norm_num
  rw [if_neg hnotneg] at h
  have hpos : (7 : Nat) = 7 ∨ 7 = 9 := Or.inl rfl
  rw [if_pos hpos] at h
  rcases bool_and3_true h with ⟨hwf, hltdec, hiso⟩
  have hlt : bits payload 0 targetBits < parentTargets.length := of_decide_eq_true hltdec
  let targets := parentTargets
  let ti := bits payload 0 targetBits
  have htargeteq : targets.getD ti [] = targets[ti] := by
    rw [List.getD_eq_getElem targets [] hlt]
  change isoRowOK (bits payload targetBits 65) cand parent
    (parentTargets.getD (bits payload 0 targetBits) []) = true at hiso
  refine ⟨targets[ti], List.getElem_mem hlt, ?_⟩
  have hs := isoRowOK_sound (w := bits payload targetBits 65) (added := cand)
    (parent := parent) (child := targets.getD ti []) hiso
  rwa [htargeteq] at hs

theorem scanActionSemOK_sound_iso_terminal {parentTargets terminalTargets : List (List Nat)}
    {parent : List Nat} {cand targetBits payload : Nat}
    (h : scanActionSemOK parentTargets terminalTargets parent cand targetBits 9 payload = true) :
    ∃ target ∈ terminalTargets, ∃ e : Fin 13 ≃ Fin 13,
      stateOfMasks target = img e (insert (decode 13 cand) (stateOfMasks parent)) := by
  unfold scanActionSemOK at h
  have hnotneg : ¬ ((9 : Nat) = 0 ∨ 9 = 1 ∨ 9 = 2 ∨ 9 = 4 ∨ 9 = 5) := by norm_num
  rw [if_neg hnotneg] at h
  have hpos : (9 : Nat) = 7 ∨ 9 = 9 := Or.inr rfl
  rw [if_pos hpos] at h
  rcases bool_and3_true h with ⟨hwf, hltdec, hiso⟩
  have hne : ¬ ((9 : Nat) = 7) := by norm_num
  rw [if_neg hne] at hltdec hiso
  have hlt : bits payload 0 targetBits < terminalTargets.length := of_decide_eq_true hltdec
  let targets := terminalTargets
  let ti := bits payload 0 targetBits
  have htargeteq : targets.getD ti [] = targets[ti] := by
    rw [List.getD_eq_getElem targets [] hlt]
  refine ⟨targets[ti], List.getElem_mem hlt, ?_⟩
  have hs := isoRowOK_sound (w := bits payload targetBits 65) (added := cand)
    (parent := parent) (child := targets.getD ti []) hiso
  rwa [htargeteq] at hs


theorem consumeCertScan_sound_scan (parentTargets terminalTargets : List (List Nat))
    (rowP depth cost targetBits : Nat) :
    ∀ sis s,
      (consumeCertScan parentTargets terminalTargets rowP depth cost targetBits sis s).1 = true →
      ∀ si ∈ sis,
        ∃ a payload,
          scanActionSemOK parentTargets terminalTargets (unpackP rowP depth)
            (candAt si) targetBits a payload = true
  | [], s, h, si, hmem => by simp at hmem
  | si :: sis, s, h, sj, hmem => by
      rcases hg : get s 4 with ⟨a, s1⟩
      rcases hp : get s1 (certPayloadWidth targetBits a) with ⟨payload, s2⟩
      simp only [consumeCertScan, hg, hp] at h
      by_cases ha : scanActionSemOK parentTargets terminalTargets (unpackP rowP depth)
        (candAt si) targetBits a payload = true
      · rw [if_pos ha] at h
        rcases List.mem_cons.mp hmem with rfl | hsj
        · exact ⟨a, payload, ha⟩
        · exact consumeCertScan_sound_scan parentTargets terminalTargets rowP depth cost targetBits
            sis s2 h sj hsj
      · rw [if_neg ha] at h
        simp at h


theorem scanActionSemOK_action_cases {parentTargets terminalTargets : List (List Nat)}
    {parent : List Nat} {cand targetBits a payload : Nat}
    (h : scanActionSemOK parentTargets terminalTargets parent cand targetBits a payload = true) :
    (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5) ∨ a = 7 ∨ a = 9 := by
  unfold scanActionSemOK at h
  by_cases hneg : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5
  · exact Or.inl hneg
  · rw [if_neg hneg] at h
    by_cases hpos : a = 7 ∨ a = 9
    · exact Or.inr hpos
    · rw [if_neg hpos] at h
      contradiction

theorem scanActionSemOK_sound_classified {parentTargets terminalTargets : List (List Nat)}
    {parent : List Nat} {cand targetBits a payload : Nat}
    (h : scanActionSemOK parentTargets terminalTargets parent cand targetBits a payload = true) :
    (¬ ForwardGeneratorViable (insert (decode 13 cand) (stateOfMasks parent))) ∨
      (∃ target ∈ parentTargets, ∃ e : Fin 13 ≃ Fin 13,
        stateOfMasks target = img e (insert (decode 13 cand) (stateOfMasks parent))) ∨
      (∃ target ∈ terminalTargets, ∃ e : Fin 13 ≃ Fin 13,
        stateOfMasks target = img e (insert (decode 13 cand) (stateOfMasks parent))) := by
  rcases scanActionSemOK_action_cases h with hneg | h7 | h9
  · exact Or.inl (scanActionSemOK_sound_negative hneg h)
  · subst a
    exact Or.inr (Or.inl (scanActionSemOK_sound_iso_parent h))
  · subst a
    exact Or.inr (Or.inr (scanActionSemOK_sound_iso_terminal h))


/-- Semantic-candidate scan: iterate the proved finite legal-candidate list directly.
This avoids relying on any compressed legality bitset for completeness. -/
def consumeCertScanMasks (parentTargets terminalTargets : List (List Nat))
    (parent : List Nat) (targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | cand :: cands, s =>
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    if scanActionSemOK parentTargets terminalTargets parent cand targetBits a payload then
      consumeCertScanMasks parentTargets terminalTargets parent targetBits cands s2
    else (false, s2)

def checkRowCertMasks (parentTargets terminalTargets : List (List Nat))
    (rowP depth targetBits : Nat) (s : BS) : Bool × BS :=
  let parent := unpackP rowP depth
  consumeCertScanMasks parentTargets terminalTargets parent targetBits (candList parent) s

def checkRowsCertMasks (parentTargets terminalTargets : List (List Nat))
    (depth targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | row :: rows, s =>
    let (ok,s1) := checkRowCertMasks parentTargets terminalTargets row depth targetBits s
    if ok then checkRowsCertMasks parentTargets terminalTargets depth targetBits rows s1
    else (false, s1)

theorem consumeCertScanMasks_sound_scan (parentTargets terminalTargets : List (List Nat))
    (parent : List Nat) (targetBits : Nat) :
    ∀ cands s,
      (consumeCertScanMasks parentTargets terminalTargets parent targetBits cands s).1 = true →
      ∀ cand ∈ cands,
        ∃ a payload,
          scanActionSemOK parentTargets terminalTargets parent cand targetBits a payload = true
  | [], s, h, cand, hmem => by simp at hmem
  | cand :: cands, s, h, cj, hmem => by
      rcases hg : get s 4 with ⟨a, s1⟩
      rcases hp : get s1 (certPayloadWidth targetBits a) with ⟨payload, s2⟩
      simp only [consumeCertScanMasks, hg, hp] at h
      by_cases ha : scanActionSemOK parentTargets terminalTargets parent cand targetBits a payload = true
      · rw [if_pos ha] at h
        rcases List.mem_cons.mp hmem with rfl | hcj
        · exact ⟨a, payload, ha⟩
        · exact consumeCertScanMasks_sound_scan parentTargets terminalTargets parent targetBits
            cands s2 h cj hcj
      · rw [if_neg ha] at h
        simp at h


theorem consumeCertScanMasks_sound_classified (parentTargets terminalTargets : List (List Nat))
    (parent : List Nat) (targetBits : Nat) {cands : List Nat} {s : BS}
    (h : (consumeCertScanMasks parentTargets terminalTargets parent targetBits cands s).1 = true)
    {cand : Nat} (hcand : cand ∈ cands) :
    (¬ ForwardGeneratorViable (insert (decode 13 cand) (stateOfMasks parent))) ∨
      (∃ target ∈ parentTargets, ∃ e : Fin 13 ≃ Fin 13,
        stateOfMasks target = img e (insert (decode 13 cand) (stateOfMasks parent))) ∨
      (∃ target ∈ terminalTargets, ∃ e : Fin 13 ≃ Fin 13,
        stateOfMasks target = img e (insert (decode 13 cand) (stateOfMasks parent))) := by
  rcases consumeCertScanMasks_sound_scan parentTargets terminalTargets parent targetBits
    cands s h cand hcand with ⟨a, payload, ha⟩
  exact scanActionSemOK_sound_classified ha

theorem checkRowCertMasks_sound_classified (parentTargets terminalTargets : List (List Nat))
    (rowP depth targetBits : Nat) {s : BS}
    (h : (checkRowCertMasks parentTargets terminalTargets rowP depth targetBits s).1 = true)
    {cand : Nat} (hcand : cand ∈ candList (unpackP rowP depth)) :
    (¬ ForwardGeneratorViable (insert (decode 13 cand) (stateOfMasks (unpackP rowP depth)))) ∨
      (∃ target ∈ parentTargets, ∃ e : Fin 13 ≃ Fin 13,
        stateOfMasks target = img e (insert (decode 13 cand) (stateOfMasks (unpackP rowP depth)))) ∨
      (∃ target ∈ terminalTargets, ∃ e : Fin 13 ≃ Fin 13,
        stateOfMasks target = img e (insert (decode 13 cand) (stateOfMasks (unpackP rowP depth)))) := by
  exact consumeCertScanMasks_sound_classified parentTargets terminalTargets
    (unpackP rowP depth) targetBits h hcand


/-- Positive target rows become represented states as soon as the enclosing catalog is
known to represent every row in the two target lists. -/
theorem childDisposition_of_scanActionSemOK {ι : Type*} (states : ι → Fam)
    {parentTargets terminalTargets : List (List Nat)}
    (hrepP : ∀ row ∈ parentTargets, RepresentedState ι states (stateOfMasks row))
    (hrepT : ∀ row ∈ terminalTargets, RepresentedState ι states (stateOfMasks row))
    {parent : List Nat} {cand targetBits a payload : Nat}
    (h : scanActionSemOK parentTargets terminalTargets parent cand targetBits a payload = true) :
    ChildDisposition ι states (insert (decode 13 cand) (stateOfMasks parent)) := by
  rcases scanActionSemOK_sound_classified h with hneg | hposP | hposT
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

theorem consumeCertScanMasks_childDispositions {ι : Type*} (states : ι → Fam)
    {parentTargets terminalTargets : List (List Nat)}
    (hrepP : ∀ row ∈ parentTargets, RepresentedState ι states (stateOfMasks row))
    (hrepT : ∀ row ∈ terminalTargets, RepresentedState ι states (stateOfMasks row))
    (parent : List Nat) (targetBits : Nat) {cands : List Nat} {s : BS}
    (h : (consumeCertScanMasks parentTargets terminalTargets parent targetBits cands s).1 = true)
    {cand : Nat} (hcand : cand ∈ cands) :
    ChildDisposition ι states (insert (decode 13 cand) (stateOfMasks parent)) := by
  rcases consumeCertScanMasks_sound_scan parentTargets terminalTargets parent targetBits
    cands s h cand hcand with ⟨a, payload, ha⟩
  exact childDisposition_of_scanActionSemOK states hrepP hrepT ha

/-- Canonical list-backed catalog.  Out-of-range indices are harmless extra copies of the
empty row; lookup soundness is definitional. -/
def catalogOfRows (rows : List (List Nat)) : RowCatalog where
  ι := Nat
  states i := stateOfMasks (rows.getD i [])
  targetRow i := some (rows.getD i [])
  targetRow_sound := by
    intro i row h
    cases h
    rfl

theorem representedState_of_mem_catalogOfRows (rows : List (List Nat)) {row : List Nat}
    (hmem : row ∈ rows) :
    RepresentedState Nat (catalogOfRows rows).states (stateOfMasks row) := by
  let i := rows.idxOf row
  have hi : i < rows.length := List.idxOf_lt_length_iff.mpr hmem
  have hget : rows[i] = row := List.getElem_idxOf hi
  refine representedState_of_stateEq (catalogOfRows rows).states i ?_
  change stateOfMasks (rows.getD i []) = stateOfMasks row
  rw [List.getD_eq_getElem rows [] hi, hget]


/-- Representative-coordinate scan evidence transports back to an arbitrary semantic
state.  This is the key positive-only no-omission bridge: semantic legality first lands
in `candList`, the accepted stream supplies a validated action for that candidate, and
permutation invariance transports the resulting child disposition back across `e`. -/
theorem childDisposition_of_checkRowCertMasks {ι : Type*} (states : ι → Fam)
    {parentTargets terminalTargets : List (List Nat)}
    (hrepP : ∀ row ∈ parentTargets, RepresentedState ι states (stateOfMasks row))
    (hrepT : ∀ row ∈ terminalTargets, RepresentedState ι states (stateOfMasks row))
    (rowP depth targetBits : Nat) {s : BS}
    (haccept : (checkRowCertMasks parentTargets terminalTargets rowP depth targetBits s).1 = true)
    (hwf : wfBlocks (unpackP rowP depth) = true)
    {e : Fin 13 ≃ Fin 13} {W : Fam} {B : Finset (Fin 13)}
    (hstate : stateOfMasks (unpackP rowP depth) = img e W)
    (hlegal : Legal W B) :
    ChildDisposition ι states (insert B W) := by
  let parent := unpackP rowP depth
  let cand := encode (Finset.map e.toEmbedding B)
  have hcand : cand ∈ candList parent := by
    exact encode_map_mem_candList_of_legal hwf hstate hlegal
  change (consumeCertScanMasks parentTargets terminalTargets parent targetBits
    (candList parent) s).1 = true at haccept
  have hdisp := consumeCertScanMasks_childDispositions states hrepP hrepT parent targetBits
    haccept hcand
  have hdec : decode 13 cand = Finset.map e.toEmbedding B := decode_encode (A := Finset.map e.toEmbedding B)
  rw [hdec, hstate] at hdisp
  exact childDisposition_transport_img states e hdisp


theorem checkRowsCertMasks_childDispositions {ι : Type*} (states : ι → Fam)
    {parentTargets terminalTargets : List (List Nat)}
    (hrepP : ∀ row ∈ parentTargets, RepresentedState ι states (stateOfMasks row))
    (hrepT : ∀ row ∈ terminalTargets, RepresentedState ι states (stateOfMasks row))
    (depth targetBits : Nat) (rows : List Nat) (s : BS)
    (h : (checkRowsCertMasks parentTargets terminalTargets depth targetBits rows s).1 = true) :
    ∀ rowP ∈ rows, ∀ cand ∈ candList (unpackP rowP depth),
      ChildDisposition ι states (insert (decode 13 cand) (stateOfMasks (unpackP rowP depth))) := by
  induction rows generalizing s with
  | nil =>
      intro rowP hmem
      simp at hmem
  | cons rowP rows ih =>
      intro rj hmem cand hcand
      rcases hcr : checkRowCertMasks parentTargets terminalTargets rowP depth targetBits s with ⟨ok, s1⟩
      simp only [checkRowsCertMasks, hcr] at h
      by_cases hr : ok = true
      · have hrrow : (checkRowCertMasks parentTargets terminalTargets rowP depth targetBits s).1 = true := by
          rw [hcr]
          exact hr
        rw [if_pos hr] at h
        rcases List.mem_cons.mp hmem with rfl | hrj
        · exact consumeCertScanMasks_childDispositions states hrepP hrepT
            (unpackP rj depth) targetBits hrrow hcand
        · exact ih s1 h rj hrj cand hcand
      · have hrrow : ¬ (checkRowCertMasks parentTargets terminalTargets rowP depth targetBits s).1 = true := by
          rw [hcr]
          exact hr
        rw [if_neg hr] at h
        simp at h

end E19LowcliqueForwardSemanticScan
