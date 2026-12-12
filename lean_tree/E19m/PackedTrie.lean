import Mathlib

namespace E19PackedTrie

/-- Packed child vector: low 8 bits are entry count; each entry is 24 bits,
with low 10 bits the candidate digit and high 14 bits the target preorder id. -/
def entryAt (packed i : ℕ) : ℕ := (packed >>> (8 + 24*i)) &&& ((1 <<< 24) - 1)

def digitOf (e : ℕ) : ℕ := e &&& 1023

def targetOf (e : ℕ) : ℕ := e >>> 10

def binSearchChildAux : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _, _ => none
  | fuel+1, packed, lo, hi, digit =>
    if hi ≤ lo then none
    else
      let mid := (lo + hi) / 2
      let e := entryAt packed mid
      let d := digitOf e
      if digit = d then some (targetOf e)
      else if digit < d then binSearchChildAux fuel packed lo mid digit
      else binSearchChildAux fuel packed (mid+1) hi digit

def findChild (packed digit : ℕ) : Option ℕ :=
  binSearchChildAux 8 packed 0 (packed &&& 255) digit

def memberAux (vecs : List ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: as, node =>
    match findChild (vecs.getD node 0) a with
    | some next => memberAux vecs as next
    | none => false

/-- Membership of a sorted candidate-index tuple in the packed preorder-indexed trie. -/
def member (vecs : List ℕ) (t : List ℕ) : Bool := memberAux vecs t 0

/-- Child digits at a preorder node, unpacking in stored sorted order. -/
def childDigitsAux : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | count+1, packed, i => digitOf (entryAt packed i) :: childDigitsAux count packed (i+1)

def childDigits (packed : ℕ) : List ℕ := childDigitsAux (packed &&& 255) packed 0

end E19PackedTrie
