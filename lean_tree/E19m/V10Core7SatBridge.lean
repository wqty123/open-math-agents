import E19m.V10Extract
import E19m.V10Data7
import E19m.Core7Sat
import E19m.PackedStatic7
import E19m.V10Core7Cert
import E19m.PackedTrieSound

open E19BS E19V7Stream E19V10Extract E19V10Cert E19Sat E19CandMask E19PackedStatic E19AtomicMask E19Atomic E19PackedTrieSound

set_option maxRecDepth 100000

namespace E19V10SatBridge7

/-- v10 packed permutations recoded to the positional permutation representation
used by the proved semantic saturation bridge.  Index 11 is the artificial identity
used for direct children. -/
def permsX7 : List ℕ :=
  ((List.range 11).map fun i => posOfPacked (bits permlib7 (i*52) 52)) ++ [identityPos13]

/-- Extract semantic saturation witnesses directly from the compact v10 witness stream.
The extraction itself is untrusted; every witness is rechecked by `satOK` below. -/
def extract7 :=
  travLoopXP candM7 candV7 pairT7 candT7 permlib7 headers7 entries7
    allMask7 m3Mask7 m4Mask7 m5Mask7 4 11 96
    300 [TravTask.node [] 0 coreCost7 coreForbid7] (bsAt7 868) []

def nodesX7 : List (List ℕ × List (ℕ × List ℕ)) := extract7.2.2

def lookupWits : List (List ℕ × List (ℕ × List ℕ)) → List ℕ → List (ℕ × List ℕ)
  | [], _ => []
  | (t,ws) :: ns, u => if t = u then ws else lookupWits ns u

/-- Nodes in exact packed-trie catalog order.  Witnesses are looked up from the
stream-extracted traversal; every entry is still rechecked by `satOK`. -/
def nodesC7 : List (List ℕ × List (ℕ × List ℕ)) :=
  (collectCatalog headers7 entries7).map fun t => (t, lookupWits nodesX7 t)

def memC7 (t : List ℕ) : Bool := memCat headers7 entries7 t

theorem map_fst_self {α β : Type*} (f : α → β) : ∀ xs : List α,
    ((xs.map fun x => (x, f x)).map Prod.fst) = xs
  | [] => rfl
  | x :: xs => by simp [map_fst_self f xs]

theorem catC7_ok : collectCatalog headers7 entries7 = nodesC7.map Prod.fst := by
  exact (map_fst_self (lookupWits nodesX7) (collectCatalog headers7 entries7)).symm

theorem memC7_ok : ∀ t, memC7 t = true → ∃ ws, (t, ws) ∈ nodesC7 :=
  memCat_hmem catC7_ok

theorem rootC7_ok : memC7 [] = true := by
  decide +kernel

theorem permsX7_ok : permsX7.all (permOK 13) = true := by
  decide +kernel

theorem candX7_ok : CAND7 = candList CORE7 := rfl
theorem candcX7_ok : CANDC7 = candCost CAND7 := rfl

/-- Semantic validation of the compact-v10-extracted core7 saturation witnesses. -/
theorem satC7_ok : satOK CORE7 CAND7 CANDC7 permsX7 memC7 nodesC7 = true := by
  decide +kernel

theorem extractX7_ok : extract7.1 = true ∧ extract7.2.1.pos = 1140 ∧ nodesX7.length = 29 := by
  decide +kernel

end E19V10SatBridge7

#print axioms E19V10SatBridge7.satC7_ok
#print axioms E19V10SatBridge7.memC7_ok
