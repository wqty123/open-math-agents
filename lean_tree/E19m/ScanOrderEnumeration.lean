import E19m.SICandidateEnumeration
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.BitIndices

/-!
Executable fixed-order scan candidate enumeration.

The order is the scan stream order: first candidate size, then lexicographic order of the
strictly increasing vertex tuple.  This is intentionally different from numeric mask order.
-/

namespace E19ScanOrderEnumeration

open E19Atomic E19AtomicMask

def scanVertexLists (sz : Nat) : List (List Nat) :=
  (List.sublistsLen sz (List.range 13)).reverse

def scanOrderMasks (sz : Nat) : List Nat :=
  (scanVertexLists sz).map maskOfPositions

def scanStreamCandidateMasks : List Nat :=
  [3, 4, 5].flatMap scanOrderMasks

theorem scanStreamCandidateMasks_prefix :
    scanStreamCandidateMasks.take 4 = [7, 11, 19, 35] := by
  decide +kernel

theorem scanOrderMasks_length (sz : Nat) :
    (scanOrderMasks sz).length = Nat.choose 13 sz := by
  rw [scanOrderMasks, scanVertexLists, List.length_map, List.length_reverse,
    List.length_sublistsLen, List.length_range]

theorem bitIndices_sublist_range13 {m : Nat} (hm : m < 2 ^ 13) :
    m.bitIndices.Sublist (List.range 13) := by
  have hsubset : m.bitIndices ⊆ List.range 13 := by
    intro q hq
    have hle : 2 ^ q ≤ m := Nat.two_pow_le_of_mem_bitIndices hq
    have hltpow : 2 ^ q < 2 ^ 13 := lt_of_le_of_lt hle hm
    exact List.mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hltpow)
  have hsubperm : m.bitIndices.Subperm (List.range 13) :=
    Nat.bitIndices_nodup.subperm hsubset
  exact List.sublist_of_subperm_of_pairwise hsubperm Nat.bitIndices_sorted.pairwise
    (List.sortedLT_range 13).pairwise

theorem mem_scanOrderMasks_of_card
    {sz : Nat} (B : Finset (Fin 13)) (hB : B.card = sz) :
    encode B ∈ scanOrderMasks sz := by
  let L := (encode B).bitIndices
  have hsub : L.Sublist (List.range 13) := bitIndices_sublist_range13 (encode_lt B)
  have hlen : L.length = sz := by
    have hc := count_encode B
    rw [hB] at hc
    exact hc
  have hmemlen : L ∈ List.sublistsLen sz (List.range 13) :=
    List.mem_sublistsLen.mpr ⟨hsub, hlen⟩
  have hmemrev : L ∈ scanVertexLists sz := by
    rw [scanVertexLists, List.mem_reverse]
    exact hmemlen
  have hmemmap : maskOfPositions L ∈ scanOrderMasks sz := by
    rw [scanOrderMasks]
    exact List.mem_map.mpr ⟨L, hmemrev, rfl⟩
  rwa [maskOfPositions_bitIndices (encode B)] at hmemmap

theorem scanStreamCandidateMasks_length : scanStreamCandidateMasks.length = 2288 := by
  simp [scanStreamCandidateMasks, scanOrderMasks_length]
  decide

#print axioms mem_scanOrderMasks_of_card
#print axioms scanStreamCandidateMasks_length
#print axioms scanStreamCandidateMasks_prefix

end E19ScanOrderEnumeration
