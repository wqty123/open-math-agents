import E19m.LowcliqueForwardReflection

open E19Atomic E19AtomicMask E19Sat
open E19LowcliqueForwardReflection

namespace E19LowcliqueForwardCachedIso

/-- Per-parent reusable isomorphism-cache entry: a vertex permutation and the sorted
image of the parent row under that permutation.  The expensive parent relabeling and
permutation validation are performed once per distinct permutation instead of once per
transition event. -/
def isoCacheEntryOK (parent : List Nat) (e : Nat × List Nat) : Bool :=
  permOK 13 e.1 &&
    decide (e.2 = (parent.map (applyMaskPos 13 e.1)).insertionSort (· ≤ ·))

def isoCacheOK (parent : List Nat) (entries : List (Nat × List Nat)) : Bool :=
  entries.all (isoCacheEntryOK parent)

/-- Per-event positive isomorphism check using a validated cache entry.  The certificate
carries only the small cache-entry index rather than repeating/sorting the parent image. -/
def isoRowCachedOK (entries : List (Nat × List Nat)) (wi cand : Nat) (target : List Nat) : Bool :=
  if h : wi < entries.length then
    let e := entries[wi]'h
    decide (target = List.orderedInsert (· ≤ ·) (applyMaskPos 13 e.1 cand) e.2)
  else false

theorem isoRowCachedOK_sound_semantic {parent : List Nat} {entries : List (Nat × List Nat)}
    (hcache : isoCacheOK parent entries = true)
    {wi cand : Nat} {target : List Nat}
    (h : isoRowCachedOK entries wi cand target = true) :
    ∃ e : Fin 13 ≃ Fin 13,
      stateOfMasks target = img e (insert (decode 13 cand) (stateOfMasks parent)) := by
  unfold isoRowCachedOK at h
  split at h <;> rename_i hw
  · simp only [decide_eq_true_eq] at h
    have hmem : entries[wi]'hw ∈ entries := List.getElem_mem hw
    have hall := (List.all_eq_true.mp hcache) _ hmem
    simp only [isoCacheEntryOK, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hi : isoRowOK (entries[wi]'hw).1 cand parent target = true := by
      simp only [isoRowOK, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · exact hall.1
      · rw [h, hall.2]
        rfl
    exact isoRowOK_sound hi
  · simp at h

#print axioms isoRowCachedOK_sound_semantic

end E19LowcliqueForwardCachedIso
