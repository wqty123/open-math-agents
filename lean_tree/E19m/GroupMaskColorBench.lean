import E19m.LowcliqueForwardFast2
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
namespace GroupMaskColorBench
def row : List Nat := [7,25,42,52,76,449,578]
def groups : List (List (List Nat) × List Nat) := [([[7],[25,578],[42,449],[76],[52]], [9363,10387,12555,17555,18579,20747,24723,24843,33939,34963,37131,41107,41227,49299,49419]),([[7],[76],[25],[42,449],[52,578]], [13346,14370,21538,22562,37922,38946]),([[76],[7],[25,578],[42,449],[52]], [13377,14401,21569,22593,25217,25665,26689,28737,37953,38977,41601,42049,43073,45121,49793,50241,51265,53313,57409,57857]),([[7],[25,578],[76],[42,449],[52]], [13440,14464,21632,22656,25728,26752,28682,28800,38016,39040,42112,43136,45066,45184,50304,51328,53258,53376,57354,57472]),([[7],[42,449],[76],[25,578],[52]], [13568,14592,21760,22784,25618,25856,26642,26880,28928,38144,39168,42002,42240,43026,43264,45312,50194,50432,51218,51456,53504,57362,57600]),([[76],[7],[42,449],[25,578],[52]], [25345,41729,49921]),([[7],[76],[25,578],[42,449],[52]], [25634,26658,28707,29696,30720,42018,43042,45091,46080,47104,50210,51234,53283,54272,55296,57378,58368,59392,61440])]
def largeRowColorOK (k : Nat) (blocks : List Nat) (groups : List (List Nat)) : Bool :=
  blocks.all (· < 2^13) &&
  decide (groups.length ≤ k) &&
  groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
  blocks.all (fun a => groups.any fun g => g.contains a)
def unionGroup (g : List Nat) : Nat := g.foldr (· ||| ·) 0
def unionsOf (gs : List (List Nat)) : List Nat := gs.map unionGroup
def entryOK (us : List Nat) (x : Nat) : Bool :=
  let c := x &&& 7
  let cand := x >>> 3
  ((cand &&& (us.getD c 0)) == 0)
def groupOK (k : Nat) (gs : List (List Nat)) (ents : List Nat) : Bool :=
  largeRowColorOK k row gs && (let us := unionsOf gs; ents.all (entryOK us))
def groupsOK : List (List (List Nat) × List Nat) → Bool
  | [] => true
  | (gs,ents)::rest => groupOK 5 gs ents && groupsOK rest
set_option maxHeartbeats 20000000 in
theorem grouped_mask_chromatic_ok : groupsOK groups = true := by
  decide +kernel
#print axioms grouped_mask_chromatic_ok
end GroupMaskColorBench
