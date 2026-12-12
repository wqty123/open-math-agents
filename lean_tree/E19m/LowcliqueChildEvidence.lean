/-!
Lightweight shared child-evidence type for lowclique forward scan certificates.

The type is separated so computation-only chunks and semantic reflection modules use the
same inductive constants rather than merely isomorphic copies.
-/

namespace E19LowcliqueForwardEvidence

inductive ChildEvidence where
  | rep (v : Nat)
  | k6 (bs : List Nat)
  | conn (inside : List Nat)
  | degree (i : Nat)
  | lowColor (groups : List (List Nat))
  | iso (w : Nat)

end E19LowcliqueForwardEvidence
