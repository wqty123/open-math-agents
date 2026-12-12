import E19m.TupleLexCandidateRank
import E19m.ScanOrderEnumeration

namespace E19ChainKeyArithmetic

open E19TupleLexCandidateRank E19ScanOrderEnumeration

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


def chainMasksOfIndices (indices : List Nat) : List Nat :=
  indices.map fun i => scanStreamCandidateMasks.getD i 0

def chainKeyOfIndices (depth : Nat) (indices : List Nat) : Nat :=
  chainKey depth (chainMasksOfIndices indices)

theorem chainKey_micro391 :
    chainKeyOfIndices 5 [0, 21, 38, 560, 486] =
      45197252295198542524955545016862514779 := by
  decide +kernel

theorem chainKey_micro2273 :
    chainKeyOfIndices 6 [0, 21, 38, 560, 595, 486] =
      54235905411033821847403316512324324080 := by
  decide +kernel

theorem chainKey_micro_order :
    chainKeyOfIndices 5 [0, 21, 38, 560, 486] <
      chainKeyOfIndices 6 [0, 21, 38, 560, 595, 486] := by
  decide +kernel

#print axioms chainKey_micro_order
#print axioms chainKey_first_mask

end E19ChainKeyArithmetic
