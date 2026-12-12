import E19m.V10Extract
import E19m.V10Data2
import E19m.Core2Sat
import E19m.PackedStatic2
import E19m.V10Core2Cert
import E19m.PackedTrieSound

open E19BS E19V7Stream E19V10Extract E19V10Cert E19Sat E19CandMask E19PackedStatic E19AtomicMask E19Atomic E19PackedTrieSound

set_option maxRecDepth 100000

namespace E19V10SatBridge2

/-- v10 packed permutations recoded to the positional permutation representation
used by the proved semantic saturation bridge.  Index 33 is the artificial identity
used for direct children. -/
def permsX2 : List ℕ :=
  ((List.range 33).map fun i => posOfPacked (bits permlib2 (i*52) 52)) ++ [identityPos13]

/-- Extract semantic saturation witnesses directly from the compact v10 witness stream.
The extraction itself is untrusted; every witness is rechecked by `satOK` below. -/
def extract2 :=
  travLoopXP candM2 candV2 pairT2 candT2 permlib2 headers2 entries2
    allMask2 m3Mask2 m4Mask2 m5Mask2 6 33 240
    1000 [TravTask.node [] 0 coreCost2 coreForbid2] (bsAt2 4778) []

def nodesX2 : List (List ℕ × List (ℕ × List ℕ)) := extract2.2.2

def lookupWits : List (List ℕ × List (ℕ × List ℕ)) → List ℕ → List (ℕ × List ℕ)
  | [], _ => []
  | (t,ws) :: ns, u => if t = u then ws else lookupWits ns u

/-- Nodes in exact packed-trie catalog order.  Witnesses are looked up from the
stream-extracted traversal; every entry is still rechecked by `satOK`. -/
def nodesC2 : List (List ℕ × List (ℕ × List ℕ)) :=
  (collectCatalog headers2 entries2).map fun t => (t, lookupWits nodesX2 t)

def memC2 (t : List ℕ) : Bool := memCat headers2 entries2 t

theorem map_fst_self {α β : Type*} (f : α → β) : ∀ xs : List α,
    ((xs.map fun x => (x, f x)).map Prod.fst) = xs
  | [] => rfl
  | x :: xs => by simp [map_fst_self f xs]

theorem catC2_ok : collectCatalog headers2 entries2 = nodesC2.map Prod.fst := by
  exact (map_fst_self (lookupWits nodesX2) (collectCatalog headers2 entries2)).symm

theorem memC2_ok : ∀ t, memC2 t = true → ∃ ws, (t, ws) ∈ nodesC2 :=
  memCat_hmem catC2_ok

theorem rootC2_ok : memC2 [] = true := by
  decide +kernel

theorem permsX2_ok : permsX2.all (permOK 13) = true := by
  decide +kernel

theorem candX2_ok : CAND2 = candList CORE2 := rfl
theorem candcX2_ok : CANDC2 = candCost CAND2 := rfl

/-- Semantic validation of the compact-v10-extracted core2 saturation witnesses. -/
theorem satC2_ok : satOK CORE2 CAND2 CANDC2 permsX2 memC2 nodesC2 = true := by
  decide +kernel

theorem extractX2_ok : extract2.1 = true ∧ extract2.2.1.pos = 13748 ∧ nodesX2.length = 320 := by
  decide +kernel

end E19V10SatBridge2

#print axioms E19V10SatBridge2.satC2_ok
#print axioms E19V10SatBridge2.memC2_ok
