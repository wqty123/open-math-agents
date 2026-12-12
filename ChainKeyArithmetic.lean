import E19m.TupleLexCandidateRank

namespace E19ChainKeyArithmetic

open E19TupleLexCandidateRank

def chainBase : Nat := 2289

def chainRankDigit (mask : Nat) : Nat := tupleLexCandidateRank mask + 1

def insertionChainValue (masks : List Nat) : Nat :=
  masks.foldl (fun acc mask => acc * chainBase + chainRankDigit mask) 0

def chainKey (depth : Nat) (masks : List Nat) : Nat :=
  depth * chainBase ^ 11 + insertionChainValue masks * chainBase ^ (11 - depth)

theorem chainKey_root : chainKey 0 [] = 0 := by
  decide +kernel

theorem chainKey_first_mask :
    chainKey 1 [7] = chainBase ^ 11 + chainBase ^ 10 := by
  decide +kernel

#print axioms chainKey_first_mask

end E19ChainKeyArithmetic
