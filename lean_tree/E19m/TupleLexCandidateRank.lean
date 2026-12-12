import E19m.ScanOrderEnumeration

namespace E19TupleLexCandidateRank

open E19ScanOrderEnumeration

def rank3 (c0 c1 c2 : Nat) : Nat :=
  (Nat.choose 13 3 - Nat.choose (13 - c0) 3) +
    (Nat.choose (12 - c0) 2 - Nat.choose (13 - c1) 2) +
      (Nat.choose (12 - c1) 1 - Nat.choose (13 - c2) 1)

def rank4 (c0 c1 c2 c3 : Nat) : Nat :=
  (Nat.choose 13 4 - Nat.choose (13 - c0) 4) +
    (Nat.choose (12 - c0) 3 - Nat.choose (13 - c1) 3) +
      (Nat.choose (12 - c1) 2 - Nat.choose (13 - c2) 2) +
        (Nat.choose (12 - c2) 1 - Nat.choose (13 - c3) 1)

def rank5 (c0 c1 c2 c3 c4 : Nat) : Nat :=
  (Nat.choose 13 5 - Nat.choose (13 - c0) 5) +
    (Nat.choose (12 - c0) 4 - Nat.choose (13 - c1) 4) +
      (Nat.choose (12 - c1) 3 - Nat.choose (13 - c2) 3) +
        (Nat.choose (12 - c2) 2 - Nat.choose (13 - c3) 2) +
          (Nat.choose (12 - c3) 1 - Nat.choose (13 - c4) 1)

def tupleLexCandidateRank (m : Nat) : Nat :=
  match m.bitIndices with
  | [c0, c1, c2] => rank3 c0 c1 c2
  | [c0, c1, c2, c3] => Nat.choose 13 3 + rank4 c0 c1 c2 c3
  | [c0, c1, c2, c3, c4] => Nat.choose 13 3 + Nat.choose 13 4 + rank5 c0 c1 c2 c3 c4
  | _ => 0

theorem tupleLexCandidateRank_zero : tupleLexCandidateRank 7 = 0 := by
  decide +kernel

theorem tupleLexCandidateRank_last3 : tupleLexCandidateRank 7168 = 285 := by
  decide +kernel

theorem tupleLexCandidateRank_first4 : tupleLexCandidateRank 15 = 286 := by
  decide +kernel

theorem tupleLexCandidateRank_last5 : tupleLexCandidateRank 7936 = 2287 := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem scanStreamCandidateMasks_map_rank :
    scanStreamCandidateMasks.map tupleLexCandidateRank = List.range 2288 := by
  decide +kernel

#print axioms scanStreamCandidateMasks_map_rank

end E19TupleLexCandidateRank
