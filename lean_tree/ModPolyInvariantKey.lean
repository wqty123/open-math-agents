import Mathlib

/-!
Small exact modular symmetric-polynomial invariant key prototype.

All arithmetic color updates are truncated modulo `2^64`.  The key is not intended to be injective;
it is a deterministic permutation-invariant routing invariant whose measured round-2 buckets are small.
-/

namespace ModPolyInvariantKey

def modulus : Nat := 2^64
def wrap64 (x : Nat) : Nat := x % modulus

def coeffA : Nat := 1234577
def coeffB : Nat := 891011
def coeffC : Nat := 314159
def coeffD : Nat := 271828
def coeffE : Nat := 161803

def vertexPoly (x : Nat) : Nat := x * x + coeffA * x + coeffB
def edgePoly (x : Nat) : Nat := x * x + coeffC * x + coeffD
def finalVertexPoly (x : Nat) : Nat := x * x + coeffE * x
def finalEdgePoly (x : Nat) : Nat := 3 * (x * x) + coeffB * x

def incident (B : Finset (Finset (Fin 13))) (v : Fin 13) : Finset (Finset (Fin 13)) :=
  B.filter fun a => v ∈ a

def countIncidentCard (B : Finset (Finset (Fin 13))) (v : Fin 13) (n : Nat) : Nat :=
  ((incident B v).filter fun a => a.card = n).card

/-- Exact small initial vertex color: degree plus counts of incident lines of sizes 3/4/5. -/
def vertexColor0 (B : Finset (Finset (Fin 13))) (v : Fin 13) : Nat :=
  (incident B v).card +
    12 * countIncidentCard B v 3 +
    144 * countIncidentCard B v 4 +
    1728 * countIncidentCard B v 5

def edgeColor0 (_B : Finset (Finset (Fin 13))) (a : Finset (Fin 13)) : Nat := a.card

def vertexStep
    (vc : Fin 13 → Nat) (ec : Finset (Fin 13) → Nat)
    (B : Finset (Finset (Fin 13))) (v : Fin 13) : Nat :=
  wrap64 (vc v + (incident B v).sum fun a => vertexPoly (ec a))

def edgeStep
    (vc : Fin 13 → Nat) (ec : Finset (Fin 13) → Nat)
    (_B : Finset (Finset (Fin 13))) (a : Finset (Fin 13)) : Nat :=
  wrap64 (ec a + a.sum fun v => edgePoly (vc v))

def vertexColor1 (B : Finset (Finset (Fin 13))) (v : Fin 13) : Nat :=
  vertexStep (vertexColor0 B) (edgeColor0 B) B v

def edgeColor1 (B : Finset (Finset (Fin 13))) (a : Finset (Fin 13)) : Nat :=
  edgeStep (vertexColor0 B) (edgeColor0 B) B a

def vertexColor2 (B : Finset (Finset (Fin 13))) (v : Fin 13) : Nat :=
  vertexStep (vertexColor1 B) (edgeColor1 B) B v

def edgeColor2 (B : Finset (Finset (Fin 13))) (a : Finset (Fin 13)) : Nat :=
  edgeStep (vertexColor1 B) (edgeColor1 B) B a

def supportCard (B : Finset (Finset (Fin 13))) : Nat := (B.biUnion id).card

/-- Low 64 bits of the round-2 invariant. -/
def key64 (B : Finset (Finset (Fin 13))) : Nat :=
  wrap64 (B.card + 13 * supportCard B +
    (Finset.univ.sum fun v => finalVertexPoly (vertexColor2 B v)) +
    B.sum fun a => finalEdgePoly (edgeColor2 B a))

/-- Full routing key, lexicographically packing support, line count, and the round-2 invariant bits. -/
def key (B : Finset (Finset (Fin 13))) : Nat :=
  (supportCard B * 16 + B.card) * modulus + key64 B

end ModPolyInvariantKey

open ModPolyInvariantKey

def decodeMask13 (m : Nat) : Finset (Fin 13) :=
  Finset.univ.filter fun v => m.testBit v.val

def row0ModPolyFamily : Finset (Finset (Fin 13)) :=
  ([7,56,73,448,1537,6145].toFinset.image decodeMask13)

#eval key row0ModPolyFamily
#eval key64 row0ModPolyFamily
#eval supportCard row0ModPolyFamily
#eval row0ModPolyFamily.card
